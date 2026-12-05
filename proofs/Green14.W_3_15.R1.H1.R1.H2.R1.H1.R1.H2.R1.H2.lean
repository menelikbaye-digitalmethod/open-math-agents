import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2`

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

def rootR110 : Nat := 0x2000000000000000000000000085000000000000000000000000000
def rootB110 : Nat := 0x2002000000000000000000000000000

lemma r_bits110 : ∀ x : Fin 218, Bit rootR110 x.val → x.val = 108 ∨ x.val = 110 ∨ x.val = 217 ∨ x.val ∈ ([115] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits110 : ∀ x : Fin 218, Bit rootB110 x.val → (108 < x.val ∧ x.val < 110) ∨ x.val ∈ ([121] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed110 : ClosedState 218 (rootR110, rootB110) :=
(br 97
(br 126
(br 145
(br 76
(k 8 15 0x18b072fc1fd4e812367f87fa6cbf4589b2fc7fa9cda26c4899280a9d03030a747e561bf2b0a795c3c2bcbf22b2442531b8aba75949010ea6d4e90314e43c3c95b7d022bd0f71acc7d9c62632b3a50623e7b0c9a79c6870e33da572f3a566262cd22ae91c667acc576625193166a9536c7236958f64d83ed8e95d04ea21e6fcacc7418e3131296221fcafa0b1e0295022d0695ac8aca0c914c6220c7254fe4e9474fd16830a1aeaa2989d65214662c051119b29565930d14e5989b2fc295425897e66cacce37cc7066adca56fcac3f98e9b0df9e92b41d9a3344eb7d7e8b41859a952252c57b3466a62555feb120e1fd36a30b11c652a089b22cb328e62bf3abe4a5858a0e56254a32bdf62bc571039795e6b12f63c7c45b3d662dc9e8c780a94a321a7fac536e5)
(br 103
(k 7 11 0x752066a20622950b311a429d2c74dae42fdca4087514e819a848a54e5206229d0c74a9093a501409ca27aacc5c7dc0c59936c7136e58884194e19d663ba448109b1de373118f019aa942fd162ed2a2fcfb818bb13643cbb4a9c45d94ea3868910ce6fa2d6628cb31161c53abf26251a6dcab1)
(br 139
(k 7 11 0x2c4bf039afce241d8210f43a0494a6aa09d5663ec488775dd3c729075dd645da574558a5422c835886b2567da0d5e1d4b15987f1628b21423656df5fa7437c58aed060b13bb7cb31bf074584a9d44aa355e1be579ac8f95efb43a846f8df1be33aed0637d1610667579451bf1f3ecfea51223f85da1c3fa0458902956091b1fc8dc3c8493d8daed0aa7)
(k 9 16 0x1074341c663c568243486ba452c066b4f09d5b895a54bf5790738c4eafd1641c1169164afd4609164a8ca107119d16518a319e06b120e8ca9536ff0959685195e9512a669d29b1d2b3a0c2428c51a85f238cc70ff4d9c621e7fa6d8e5b37c71acd4a10645936ff43459916e358cc4244bb43ce51cb514c501131878e360922809cb5917643ea22ece5a0895276b280a066a18ab921a9127429e1a819022ea54579365193ae58888c89da0a8a3ee6b031424d536c713f516caac89d9ac344e946e5648a7334950a353a745053d64a85f20ee458a7bee061c4c12858e728b314e5094c2e536509c45099c53a3ea340cd44e881cf50227efb262c74344eb951b1109eabce2488512453a3147550be44e8aa4362a28238d0d9ad3c869c7313a84894c714a851cc5cab10e58d88c9f683c0c51b95022327dc0ce54e89d2b3358689b23ea163b26e2870a7304b118e72ae54620431d1a10e51b944394f74946bb40ae45d877518b728d161f47f9d5f2598671fca329ebb72ac53628c87a1c43ac43d842b1d0ec9066cd4aa6285d8cd87a576542a0442a2a13671b3447d06e963a34434c751863a6c60ace962ec434fac72cdd275508a317e8b146515622c4715fbe4418a34db1c5f90f4090f37d623aacc9e840a6d464ac832cc9b588710fe338e2b15fb953a2bc6090f2ed428d14e8f93d71a0e2bcb15d8b1235ca87052e6266cd6e22fb6f2fd09336a215ebb4aec21eca3ae9d52b29))))
(br 134
(k 9 16 0xa1c64eb2b4bc879763edca8bd644e65628b494e49cab2b110e2b3454cc065e237494e49cdc4588992455f598bb242ee3e2ee4e2445f9c7451465f9632504ad15632d4c6362846489d2856e6317e25caf1fd62751beab28a9c8cd516a298a64274df114c62c5313a971545314cd1ca2c5e56f917e66a869f84c962e51222fd32c52aa2ea565a4bc58b944bccd4cb16724ac9fc6c08b34aad2a4890346d32c508d58b96631124e2c54758cea47d76284b18789cbfc9794e2f8de3f98e19b3957d8c4c57e285d222caf2859adf16266c3c7499a58cfe3355e22a72ac4e93352e2fc5788150b35be1924eadcdf45cfc6697243c58b2511b1a620b9aeb14e507550962668e55cd95ff4b95850aec31caf8b9079f8999388fa58d7394bb97a1c1a45da045d95e71629429512f5089d6b9ca28ea13a88d2743a8aaa164a8c5d9464e95e49ca74adcab17dca4388713a9113489591f5daad022ac558ab40a542fd5675488bf2bc46d16a30bf5783ed1b22ebe6517e7551a45922563a536810ee9595621ce94d97e8d5c85994f0108f29c47cf6ab3486790349d567b37d029507da4f01244f63ed1e8711b48afc404b23888d17e7548902a34e88d0cd21d924bca33a51a3a45db34a340954146459773115e51976439be554689d1465d955029508f26c772cd2217651c6e6275508af49d032c31b2868d9d2286757f887a2c22ccdaa972970ea7f12aaf959c44693a49c8da450f4a857916cd2c291117313aa3c7d9363b88f1dc819fe9b3aa8d6335)
(br 156
(k 8 15 0x10729e14a9ab7e8a6bcac4446f92e4e95f2f3a4939352951f6f8e387ac41732938e1f059582c49d9389d222679fa5c23e2eaf7dacc9799a82a3e45c5d3a447cab2bd32528a522ec950b345c9114e8499c70f45d43059584e99b1125a222a34ec7c469325293a19c35abd42294529951f177db1c978b3938bb1fe561f659c9c4da0f2f0b92860a58cacce464465117fcaea22ccd726cfb4ac26c82a9e56ff0a30ee677da56ab9f8b0a8ab335d070a1136b17fcad1626c82962b324a41632d741c4bd3d8bbec26cb3588539aeff82cad3b030ff2763e22cbb8390781899c1d1f7188ba849d22ea51293fe1e889458bac49495643c87a9dfecd0af8ba1f0595be4818828591c53158bfe5614a5cc163250c5c93a4054ad725e15e53d0d632b14a20a9d38899296022e49ea3d62fb8b8638a55da672f21c5c9f6a309795ac63ee5)
(br 57
(br 149
(k 9 15 0x292464ea46562455332f0952c61e132559dcbf8dbe42fcdf20693877206a24abfe32284b10eea5142539ae991564c8af3a8af1fd4a9517e9d1425397ec98dd04284b1718e38a87b8f8a129e365c91b14e59c3c4e96259c7ee21625793a9512e4995ea123eb33a87729c74afcd717f1524e405be256371f55cd45393a5f99a1027fcd48d4a8bf49ca88f913aa8a56a69ac7c31cdfb39554d63eff55859b1c37d032567aff11f3fe7a406822dcb129c5894e95988ec4ab5d331127a8aa8a28b3d7c84ea4c7286fcce8ac905999ce9578fe254b36fa96824f42c4c9275ca4bd4f37d4b418888aa3ec7115b1c6c9ed84a0a03459ac5c25d720ea970fa394e29358872ac48ba227faad1a2bc649beb72c47c99272a9c6487d4c622b34c8f931c7fa6a711fe2048ba34759ab7c66b249aa2a87acd421be29cb3a59e45c8d6418df59ac4998f9396360e538c6e96163456fafd3a41c6ba630f27aae87146c44aea8a162e54695d3abfc8d8a2c5d0f2971b3891b28b17608afc6d0f3dcd52b29132255824f4298cf350fa4ad1562122ab12249ac43e8b741a64524a0ccd3d3ba941f6a2b055e4449152857a6448a8ac158a54579f22ecc72be9215f1ba08ab18e932bc5ea1b1845945444ff4b8ff12e33d3c7287f4ad1526b11337f9555163eab2529a89549e7a39495a2abce25051117e8b103a7a8a93be448929588bf29e822cb414d55588b940d2711ee6a0e2699e8389a4b1a2a553a2064a61ea72c64461ee314b5158e1ee1e93c7d6705)
(k 8 13 0x6b1432fe026baac6b94e47cd7253074aaec6b857aee0e8b0bb1ae255773d0ab5d9de3e2aa6ba1e8b0a52c4a18b8a194aee0ef917e45dae17717a188b8d74b0a72e5464aaee3ee518e41d163e576e310f3d9311929ac5d2727aa5cbd664552545c99a2c93aad7e49d33262929254d62f4b6b835ccc53cbe0f0325eab8a9b94a62fc5254b3b88ca3cbfa9b963e1ae64c5ca2a82f9838a741c83a544a60e5fbe4518a3294b14794e2ad175fb9686414bb71c6c97897a52e31634063f35938c12830941494a22203639ac7d8e26b5f49c64a032f818828992949da0c9c479051debe97c6c5890214b3d82a6b1f7290358c4d51e97d2c3fc9c8f9272531ba49dc4b6a60a53269272a3e96a1d84a08bba2c1c47cb99a8a0a236f968c9162e512a50aee534f12f35ce5818e523e9623c5da864e52d538dcf62efb))
(br 46
(k 9 16 0x43d1b1d4ab07f8d9bf4111b3f916578df55c440a12faeca0a227f22aafb18ab38c1414ad747a0e9585fcaca0c1c52b5e363eca1a026b8bb7d8df95aac9a8bb0ff2b07f52b5e824ae231b4a9410df5dcd4959be5646292b41888fb4ae6aab2363252e444c94d576a7135888fbac8839f7631bf2ba0ac5031714b192af7d845e8a9737c6faac444a4a6a88c152e4d5beb921e4464ee395acc8c9358f8c914a88cb4648a7c5c4c94b49a0a0b270b929ea15d88ba9603357d88dd051114243d01afcd5057192f2362962f411322ad2b11046a84a58b86fa5557352222568212641d05424d4e25254123f4559c1656c70f645d764c52f082c953117335879934f599013257e23cff20a889179aae51b6b85dcbc5da37418391527f251459794f58e6b170fe47c9c9286b9dec2838a135e7b1b7d81be958c8c98dd044598e7f862a045fa55571114a1d542598df2fd573505faaca1b18e211551526c759c1657030d78788f2fc55c662e20a8890aa32ee3e20ab920ac70b3639730f135b08c7a0941a2c5c264ab88bfe5626b174453116325157190b129dfe5c8bf2cd572b818529732715182c7c2c643aac53d2b4ab1c5287f58a3e83177d855cc4c513251c7c589462c63e8f0be3b8a52c51efb1561f4b9519414c54ad720a9aa224952ba0a62a70a36491f1413f9173158afe36e522e539ae28c8f3fe3e1ec87a2cbb8385d8bb83c960647d270a18faedc62c4a141c9916658c5d45053c3ebe08bb18e26fc4532ff38e5650c285771f16252942132cd4154f2b1425899a82c1c5da0ae315e5392a4c9354953158afe36f9)
(br 167
(k 9 13 0x5dc7c335165dc1c43d165db94879071771f7c8cd4151f63b8c0eb310df49c956635c87a9c98a5e93accf635c4eafc4d4a592a3cb3458538b14d467c44eeb95d84062b2f2829aa0b254dc0c15ec79382e65f0388899133051d428e0ae50e5829314d622c78f89aa3c72a5c4a88f72abc5caec14d0e4192d4d51ec78bbec7c8ff589195c5415287cb8c9ab1c878958cbfcea454a08df38cc798c4532254638bb7292b11454599365392a2dcdf19d62142c72559b0f94845906af12e42a74b909322d6641b1e2e116b138cb911614a5099d8e38d5f6306725d7225dc60eaa1264a563acc5152e20c7b938164ce2fa4d3381a760b2b0bb8f8bb838772edca22c87b1c63aedc6146e51060af27478775dc5c3255e1ec5094a4ea3c47a8e3e099294a68f8bb1df624c6395e8315e2958e4b18e9b12a408b13aaec7fa2c598b36f86facd5e1432938d76252b1414ff45d161374b3a45294950c141dc6750b358e51046b1cdf2ee522ee2e126c782ae6561119889392acc28cb96b94e4c5274bd667b125529332c57e8393159a2c928b96b94ebb22a24c8f8ba4efb2329288acbd254ca6c19cea4c8285164dbfc28288a0a9359936c7289055ccae0631)
(k 9 14 0x808339475b72afc4f5198bb5c405191cb255f893cf51922e93c95af030e55f93d395036bc6c87a36e313549472cf6361466f25238e829aabc28325524ee505294d6c2505294d67a14ac74d5c68f93911129519767726c818815d88123dcb3d97bec459599ea8a125accbe064f52d18b29177257cc1c4bcbf88a828291b22cbb0df3b8fb14ae9252a12f849c6d2931ce333b36c6575692822fcaf9ad864e4b4629beaeca462903335193a94a1ec6395e9322c9d82d04a8a220915cba4d78d89b1adbf357f9173e44e93252d04639be236bf37cff41d1637ccd57866b1caf0d6df46ca40d6df8bcd40eea12ccce2649320d8e142ff22a66afd163355f05a2cac2eccd23c3361ee317619b494d50593bed8e0e32fe4f1b0bb33637077c91b14a5253d8dbedca454bb2968a9760cec521e3ee22c766d8c18ecd8dd142cd62668ab5f9412dd1182c9c35c53c3c2e58f11a584e956c52844eafe4e31c8b66911465beff9589ac6d1541c35e373d1ae93c6435e662665e3ee4f25172b18b39389d294464ea9b29c7498aab7f84092238aac4ec1499a2cae0765)))))))
(br 91
(br 130
(br 149
(k 9 15 0x2c4a128b1b2bc38d42f915e2be66132af304e62e29326e36d116223aff4344dc6d3225d72e5087ac4a1949c6264a52c4a18d88fa65450837fa94a297e4dac447d2eb97291b2bc971fe2fe369317e7f47c2be36e36883e8ee4da9443d1f22d064da64878938d8939ca858f630d14988da4ce608d8da9ca5236395d6993f8e513244942d1578a5264a126d8e3fcbf4fcaf17e57a4c225321af39529fd17371450e74b33539588b14b897272c74d845c3494a02b0be4a5a4e66927a2b448ea8ae54c8718af39be40eb4b94a8a46d3338c368e633a4c6b9cb1d427113622d1a112a76088d12e9b5c83447722d267d136751c61ca933994586a356247d372668fc6cb923ec75289faec94a36a29c6f92367190f47ce6d123ec750c842e4539ce1e14e8524dd609b1ad0a47d0643d26a121e996389338c175425c9631f4b916b3052e4a9ca4f653e90d35eb252c90a82cd26687d648dd145fc9cc626c87b5cae90a1c51166afd161113994e13d270f49d660b28fb8c47e96999ac1ad26a104e6b29387a4eb305099d2635a6d8e14f1b17321087acd33011365cac4aa8d79c972a29c44c94aacc45ca9d)
(k 9 14 0x23ebb04053b1f0f645977071768fb8df22026b1fe879ec22b0120e0e8b6884e8529431d404d65dc7c5db8d8e0d6444bf45cdd0f0775198e5dc7dcb331274ce02878c10da9b15960a2e721ec9b22c99a4f011670f6889d26497a845095f5193a578f72708b9cc3e1a2b61ee020654ca8c9d6bc9c6395e3d9173304da973994c3df31302ee0f3f0ff9ba2e1a13b0d43d6623a8aa4f3726e87a9c043ada3e4eb312f49d3abf72bac132215431d132d71624754550aec2fcd79f91d35e6e8b8691338c4d9325294550c7450d3f83c3c23e775296251542bb7c83aae48d15e60a845253d11647d04ba92a94899c621b515043bd24ea9914f0f688cd1a31d1269b12f56e1b1347c21542294b9286725db8d8e4344feb6d70a79fd0c2757e1cca0a743991699479360fe7711a1bd0a3fcfd4f3714629c8f10a77528c74e8d10b6774cc7dcb1b))
(br 76
(k 9 17 0x39419a8e9d5d668c1c22e2610711958a34ac8ac4ce94d887a3aa510b5508b19c759ca1e4f471a0e9bcfe3b1568896a73711173112b22d06454c56488b6b835cd74b0856f98e51a6c9ca468b21f2b20e5fbaceb291926bc44544e34ae7e57a124ac5fc8d16107a8a22cd2fdd71d8689b25e7d2831f11b8fc2428cb194c344acd1a48a19ae7a29c8da6d46257510d6d197c748f8b195c45caff166998e515ed12ce4e6f8df2461e626c74d91d43d072ba6889bb7d3986c4c639ca399599c8b321b1321abf8ac8d1617f0d0b397b95d611551502df13a39c3c2062674b1c2272d5291d49e8a1671d8ab445786b4e8a2b7d0f45c344565ee595c047285fc9cdf1ae274af80c4c579bf3323e0bf92a8daf4b35888a1ed741c8393f52cdf5fc8c1dc8335e661066bce61f134587fa8c89b1cdf43d3621e972bc33506df21e14f0f669cc296399fe4e222673955e19c836f9ac9b0ff35d0d9f87720cc535e664450d6f8691fcd787a2e5619b074ad13095b35367188ebfd0f89898ad4c55f99c4d94658b9636f9)
(br 148
(k 8 14 0x2ccc70b53890b0d046d3ae55fbac7493f43c5f89d669624544751ac52aa7590bae1a285a30714b5185aa6c95a85be285d637c9fd6c585926ba1f4b4ac4fe56eb4089d0e240ad43a5393aac5162e49d0e995a844350a21adf50886a14869d53a50d2b21b1364a6d8e0854dae4a113f0fa8b8a9153aac5a22344ae229d18226e22456c211aa72765e9e9e422ceb4351b23675917114eafc50e96286bf75a36a30c19892b4bd614e61a1a446cc622b172bfc214c221e5da6ca228d0258416642511212fcd25b54528b51289c4b2a1e6b89b1258dafdca814e8b520e8da14314e20ff8ed0d0a4251b44e4a8104ec4e4a44ca34294542226839945d8a19cad447d318db9489c9562f9)
(br 58
(k 8 12 0x2cc8991d4be1a44d661371b63bb452a3a3acc914297bb43890228d213a5431d8688ac4da3071828a8c72570d9782e8e551a2674a96821c6b334493c34256e9508a328582c78ec049c93172a3225672d0c95cbce98690911f449424dc544c62ae512d4c6ea49d2db09719cc35924c4a123e95b1c8a91597b45da425150b18ab44262b18ab968226ed1394a89515050a54495d06ea6092b74a042867244d2b1d29b63939226c16884da8cbf72dc63aff)
(k 9 14 0x68c1d010c743472a4295a96035921a7289b4348db94639cb6564bfc689ca395fe3fc74c054b410774be1a1371b6388b236d183895a2c74b1c95a1e2c672d17fbb446e8a47c276427fa1b2b44ca28958bba1a6e5a98c6eea47d0d2273122683c84556624c68b1b4285093b1f09b5ac3c5199a22ca29f5631b9c85156298a131b1168dc1c42696998af2764e504c98dc4e4af920e21a68c1c5a92d4cd3b018890126e9f8a125e57078e886ad48996686a142568dd1450c548568c1dda3944e6264e61a72d4c38942638a1688d1a0bb46296a7288513664a2472a748a1ca9d286639ca9b8e599a5681b2c44638a1688429cab92d474a85031d7f9131624e9431b1ca25d07629c47290f1431362858c6cff1370f5ace41e44b8ff51a256a4ac19b3343e7ac53953b11087ad5365191f13671c6c288ed38cad3a44d0743c90a62a28ff8ec6d42857c880850c34e57fb245f8eb838b580842ae451ad4216868da8451b04e97f886a85931d2360e2b52161a638eb0a38db460e1c4a131c21542d17fbb450e3a8786b56cbb8f893d6c83aedc621e9b16a9720e869fe57a1ea120e4f52d4e61e86a4a9d95899d0c5789d9989d93c96260df3c99a51ad42047d4d91eb1146496265159a26e420ca8f58a7490a628ea726288123e8a2249b23e4a4851328d0aa18dbe6be63)))))
(br 98
(br 116
(k 9 13 0x57c4495a3623aaf295171708194a22555455288b8ec845d8df15e45c6e3a22c5ca5caf0a58d94540aee42bd08f48899a3d1b5291b558578af55cad2a49c5797645aa33314b1b5e808f48ce5be4ae4f1359c148296a5583596337d07115784b95f2b11b98c757aff03fd8d2e0fe4b8971fd762371157cac578ab252af9586694b115dc852a127979054467e9714a48abd6646c90a5c95abc2068a82aed7afb1764ba4e6f96a55905578ab2051d9089729cb50df52a2c47abc57aae2e49caf12b89b7d660ce102ab96a5c23cab99a2c55aec273175588ea34a59b9feaf5ec0440a0229c908b580919b89d49c88b80c5c80845c051a19ca7aec23ccf0140aae6a12b2ed031904d99c7daee6b2104694a6729e4797e8b9ac057a25637e8e9fa6ca7203170b333a645f8bf28e7f33833917358093f53d76ab8887105fa2e232b2ec4dc9b9dc8f5294e1be7323cb959a460b03)
(br 111
(k 8 13 0x1028cc5d212f4142cd48652544af8ec342bc998891323a099a8b34eab52be1a2a2af5ebfc5787fabcea22d3229452a064211d445024cad422e261d656af868af15e274af35d2c2952e57cac40aec9c9154e6568b8b888932bf2224ca6c3aa3a52932eb0ea8ba3a2049aa76221cc9d5288ea8a81435332b59c048d93714b132b71b8b88da3c9d237214a8bb2362ed2aaf868952ec4cd1e9108fa891ba0a42a55e89924445a3c87822cd3359ca744c90f4e93948c34246722764e87bad670514a24c46d4a8b1ae2614a9325e0e4048b3ad1b23b0723a8084a97b3323a80d2cf6202a54591d8dc4d1e2657e14a215031d11d5c98c465019a8b94e63a750cd2d6228ea642554b054d84089bc050d3acd447902489478c8970d69186af4495022043aa461a5c889c35331d0204cf371230d4cc4486a6e4e90d1273748c156703)
(br 131
(k 9 14 0x87a5b1122294c5457a368792e5da2b0508564a82948bb176af888bb1c60a15e3ac75114a438d5e52c151721053c75d625aa2a5ca75d847abc64bac4450abb4a888ad482a2247abc47a95171703aca5f645a1e4163606b95a367123695a2d5e4bc25c8594cfc94abd055d8bf0bb40b34468eb210971dc8b5094e2457e102a72be431d27e122af9cc15d70d0406728b2ec8c92d80a42975292125c9090abb5390d122712028f57af49586735df638d165151f27aff2429ea0aa29ec44ccd5a93f24a8f52a2e6623cbf11d3251e5f9cc5f99a5094a678d8970e6a746c4acce9b16a52a2e1e27245ccc50c6c4e895d0450ce63620a7325c3197a82ce4cd999ec7da36998fb4aca2ccd2e2559a25c4790ea1276727157819b299993346c8d9c67e5f085538acb8cacccd2f1f0e30f2668d8a12529e9214a68a9538abd76f90a5136818e9f20bb8e9f2a129cc626e9ca4af927e44d219cc74ea24c970818ea9c4992e711f28ea3e2e11d7ca22b520225c8b27622a512221b5947592a74c84b90147a944847b5da9d7b03)
(br 136
(k 9 13 0x93a36ab14355c34236bf44d56e50819f8954857614e55a549cc3636fb0b52cca78b8b321eb529d0e3ed1f24e476367f26693a36ff55be411b53c545991b5393b3d8b8a726e0cecd9f9fc44dca26cceff23a4948ea4b334dc34cc5cabf55c0c4ad5649e1a2bc86c6df649d1b24f0d0af2d6522fc8da671355b95fe49c4593a59cac4bdf62ce3f2124e546370d8293323e2764e47e368711347e4212f1f3fe6615ea51669d938af22666bfd1f2fe36ab7c8a79130cf2b7faac16667244bb978d77fc16067b08dca489aadca4345f95611aaf22c99aae26e514b579564cd17178084cd168dc5c35e370d8288b9572743c8b895335573315e8b91d112e555c6df24cd371ca295168dc5c878a5488a56bc145f88d3388b80889254459373fafdcaab81a3c4552d1926bc6cfe4588b41425636fb8b887c042067efb5987f9f6970ff5590159c9c7dc6e1a44d3316655c9d0f23a2554e12f1355bfdca157134fc2ae7a17c8f45ccc339ca3354a5992547557272570f095d54cd2fcce2ab1372c6df21dc9513ab315146c46d7e81539669117e8688b4ab248292a1fc9722d4a22d6ad70cd7c93d408bf2055611e5fcdd666708eab32b538ac9ad664a9391373faac9791eb389b960699)
(k 9 14 0xe6b33fc17b3181c544c4a1949277d9614c6070d21a4a886a456629438d4a915ec145991740d0225a7f4aa1a23aff1d63f92f2d25681a1e8b966675e84b9d74172c048b857af4b39390d45dd61428b8787295f277c90f35c489428b052a460a7ca749a8712ce3a0a545a845293728a460b5126a244818e9317cb960621aeb10f598912748b868a55ec14998ab27489b964ef904ecbe1a22c5fd463a116a119a2cd261dcbd52d460a23cbf1164eb5c8e99df225f610ab8ed45cb034cc9415715728729ae5451546627352271d8188e9af414e44e62635c52a466f032a24743ace54248c342bce21c6af29522bd82872a54892945a94b310e5a0a62511565296a811c6559c48f8e3898a52731d82a85f228229d7b1543498a3264890cac508bf55c4e3b030ab475ca23aab2a298a9d7aff0cd475313fcea4c4631dca24e88f21d4223e7726c8f23aff559452571d3354ef942895394bd11d72bfc04f5397f2b44e3b03098a9d92334a8c4cbf8ec3438cd7528ff474d72460624e1a4a848a957b050cd2ac8987f9dd9ab508b5aafcea4ac6322c3bb3452c145aafcce2ad1372be5331b)))))
(br 77
(br 129
(br 76
(k 8 11 0x4151543482a1a56419d62933262a326132f26e43449c16924149bc56829cc6c3fcd63fa0e506364065e9cc742b85fa44d7358fe1ae33d04d15291d50592424395a31d0ce63c143251d8d9cb4149c948d897c4d2380864cbc9ec6c41e8b2384883c8e1a1af3d0a31ad4b3988886a12436b3235046ba1e72c464a4bc92b44869ca3586b29c8da1a7f51ce63a4347da2624e6f1b067246222fdfe4749149cbc878bd3454a194c749c960b51)
(br 111
(k 8 12 0x1393a4ce2d436a5683ac4c64ac6d12e33d7c90a62668b92948d749155890cea4ac8f19a74a028e97c28656589374ac6d6699d57472ce89a7e2a2326137b9b92127264c9436cdc9c99280c4c5fa271da58b90b5144ee33d7ca0a6a7f833ae63a7508ed7cceab959ac3265e43cafc6c4d4ea82abe204a5172758ed2e262ac4e64243509928589923f8dd7c808ea6d9b8b1294748e95896a435727514a6689d408daab959fc103134dcfe4e525474ee0dab124292a3ab33384953ab3125638ee4aa944788f598eeb53a8b121e80ad50e06759a744dd0d1632536a4492a1b0f4760a93)
(br 116
(k 8 14 0x928b32048dc842e51b90a4a750b333aae82a512f86a2a10236d064ab1086a428a9d65e4848714795aac929d6a24943fa827fcac1fd224952133925485772fafbb4a3a7e2473d53c5469e83a032f4fd0e40433cad571125e35d01a794f2373f1154667e632369585be268fa3a7e31c8fa79197f9d6e217680cbd1346c19e8e5d98c434ff9592b8d87f2365c99c52c062675af92b4fd1b11a528fe4899d573520e14aa2c84a2c96561ac979fc19cd6435213fcac9a939485514261b473a90d1358cbfc5a9164d5473fc6dae21b2b18e868da83c8c9587dcfcdf1b0c790a4a86cbd764d52b2264261b2f21a63c8e02bd13f9289cc4c1fe7ed78d88999c58d6250a44bb9785d97c7f1ec2c4fe711159a8c70e2ffaf99e5705)
(k 9 16 0x425154348aa4486aec8a9151093fc36bec91923a871109408e3755ec0480a628990d42875414bd38c745ea6e459ca9f84ecbe423fd3f8c85e9fe5717a7f89a4653d138ece48e992539765bca72ec8e9772f0bd2b87d539764d5f73f3788b192729ae8130675414bd08197a26394c99bd7cfe07fafa041c63a1c491205cabd5f824e728e93572d3ca8a1282a726b93572cdca89518ecbc2bf139aa5e24e0b0f47c9429c573790d14a5ea6b310ea729f4fe1bc57262868fa7f8993f16f86a1282cbc3fd7df641482bfdae414752f57e4d43895f92a4451e6ae50a5cc4e31d28f3926a9c939979354e68efb28ed7105529da9a8849db471da82ce51b374782fcbc12bafbb505868769f35f415f6415ae2832516af93e9fc4e6bea39414166e414bd4765e8f2729891d46450c1656465056bbfc23298bfd7a82875246bd21a818e992bf42c6c3d8bf519474dd1e2e4919924e96a5cd5c35d7e9fc6c878fb5d9932f176202811ae8b3fa8c87a9e43c4ec044ab265e7b0598db4f33a1e8f438670d64abfc33afca786b255fe7b0ce8da6e8f5584e93f4bd0ab31768b0a23494a1ca9d294f6410ff3d91e6d82c444e68a163394462a2845fae50a10d649db2f2428ca2a92d04284b5868bf505215cc7491a3a0b95fa168228cb19cdc4ea0ea5fa32928bf4fe374105c99e6f1121f230ce20592435772f438bb0b933c3c5c8b95d97c518c933afc2968246d25769f24bd398ea3ebe2822963a570815f91e6b0be47d1cbb21a4e63a5052f90db423cd78da3a91c657b07))))
(br 141
(br 124
(k 9 15 0xab1fc52c145a93250a1c4fd2b3f81d4e28f45ac40eeb5338fb434773f858a3c52a65164d51325a9aa4452b249ba6a4fe871d5184598e8f2629588ea567f14ac7a1a648e8bf488bf64a8e962d4509315aa1c52c141fd322447f22d1eb1226515310eacf1fc83bfebe27ebd18c67b1e86a39c9848689ba26572aa988576791ea31fede16b13414ce1fe47a8cc7086294967f20a673e9454140e248c4e729ba628f1313a92b4c61e48c36a219c8290e244b54a9fc6791e3f87f9fa8c1397fa962633c8f51b1e86851324783aa3c45afc254ea22c6348b3c1f4df3f51848b3d8e1bc9babe4a545a3a3c45afcce29c9587b345099e4fc1fd9f433ed07518bd3350519efb1f698d7c43a0a28d053f9318799f4342aec334bf162ff1632915198c3e562c4cd4166e2daa2ac421b6d9faa69328acf142bb838874fc2c4ff2b0cea98671627f959b42ed0e3f9474fcbe9519e2c576630bb3ca4266b1e86df)
(k 9 14 0x50d0a2edd2bd0dfa18952d5af2125e37c859bc348a8df4a452c7642272589d2ed090cfcdf74c761a10ae916233dd28b085455393a9222163aa309490e3bba59ebb5ec1c47a5e2421d4d7869cb6f3b866a726f9f8a3222cd2bee522abd3385ea1b2f21a7490d42b3c678cf869ca16d37a8c1be12e95ecfd76192a32c4589dc3b84cc367e33c991d6569514a4890d454b13ab44b7929214999f88acd489ca6bee53f87499b470e93fd7c5d8e93fcfc76a6a3b511489113a576cf63bec13242c44fe6f94b1be55a542e5be45533130a19f6752ba8c2149493937e3a755cba58e1848ea1448a3a9c93223298d4d0a1318e9d442b5dd25b0b59589acc63a28a858c9c57a4446114a58ce43ed33152265fa15a231ca3226848bf2c52b44e2261132589473911e4c858bec2c6731351c540e2a39ca15caff1466389928cc22644caf4a18a887b44c7668e95d9216f8a50d790a5490a22e503d3fa2a12ba19fc6742976bd1431f4fe479112662a2848f428a566b45124dd2b13a4d5425252113a46cd572143354854ac7067478bb20e677485d99dae524769ff5f3e8a32ec719766727e7fa1af450dfe9f8712c6bee59c8a2a732f4dc5463b3f0fe6f885638855da4c2ee8a9cbb45466e9fc446896244448ce4cd2ecdfad94533491a8cd61b05))
(br 135
(k 7 11 0x10d454a4a969ca2b010c74986771c1431ce308b71a3e0b250a1b1e020b34cc04344b3a1c15c60a74a9632933ca1859b1cb93dc142cd056387f29cb50e2b17fa66571125238d7a21ae321b2b4b92321b2b05f918acc3656715d87cc4c86c8c868e24359f2b45c1c26b0125305598b386852a4c2960acf6384abfc2556a3fd2958be494aec808b17cb3e56df)
(br 111
(k 7 10 0x22295252f91720ee755a8775dc343c9194452a222b5749624642d5d30d9cbfc7fa028a8274919cc14889022729d9ac05660eab90ea52ce5152228e9324e496a569952c049aa1229673056390714a63a3b0190896ae45092305088a75662656b014261b13)
(k 9 14 0x8ea2223a88ba67e03d992a52e697113a58f2b20a335054c8479b40cecd5594a99888c91a238b9521454425059fc943f8999f98f1151831e2ae91fe5467e15d3f3fc3a521336c6cf63867d3ca8cfd771195880a7f1110d848409de4242511129a3922649af0d9fa8c8491108940c26420ea5ea122db2916d37af67ea386aee5efb0f942480cbd8e0fb9499ebb042976b94384a99a97a953210152a659ec78888aa028492f86aec405093fd425e9095cb1dd2099176bd9fc351504ccfcbf88be42ee1a102bd3a64222e2a9c8272bd43b3d8f0104cca4bd929d22647d89980af65e494992f57e31d9f091154748ac057a17b1d425d2394bd9cbfd472311e23e9e23d2d7f88f3959e21a5ecb50919f217493922b012032120a80b4488a0a05515d17397fb9464a0268a12909092451d1f2c99284791d404ff0d19f21748bd3e47f17a7cb3c7c97aff9c8574755f2fc1de72ff058c44c6cf72d2d462952120a20ab923aa588a3c7ca0a33c96a12ab0793365a10ae59ca96222032d4265e9920251c82c751e28e1dcd60ea488e2bd2bce5fe4749cbe48aa229cc059ea328e829354845052f48d3596af60251d2f848750a380af5fee963c4c3e47fa04bd1f24a97a5729e563e47ca3a8290b21718cd48547454436b6e34588b246bd2528a8df3f5188507186a54869c6bd1219185c9c72125b0d978b91c440972e9081428e30d38c38a2a45482d4442ca642fb9f97c2128586943908216525cc8484a5b0d918409721c4af5795b3d7707)))))
(br 140
(br 131
(k 8 13 0x2f44e57b332669f93968a1aa321a28d7adf20a86886abc99a1aa35e8af43c28c4eabecf3368933819ec4a8df40d3a40d8233d1320242a7333139999bf5b5e89120a7691a38c8f434ea9512235a4623e66455c6bd5793338c8aa074709d23e66718d1436b73943d624850f48c43d0a43d1ee3105689395e88f8bccca2c0d4a8b20a272ed2726bc161a09121516a529c489be23ca79cabc4888f2462a1727524672a35e882a450f4e5a233c5e94a51cea11f13489926bd06071b095828e38b8a7a8a91ca490c6ce35e923868cf2831b434908a56ba1ab981aec13a5da560a2c447a945396252a045d852cf592958b9452828e9f49ba3c2c4a5a0a228e9ae0629c82929414949d546b927496a1e1d6724e546514e2b18684aabc4892a5153946a9c8889176a3aa30759cac41173947925474ea4743351f398ba95a2eb)
(br 129
(k 9 14 0x7fb044bb7c3fdd2a50b133480a56224c58219dd2ab097748e9558df23674a9445a36a3095214c17f99eab3b854656ff33c51b7cd71308b12280b7c67559d613933aac415464954a58bacd60e28b0a3295ca26b5fa3c6c20272c44ae4754f99915a38810e2a325d9eab89a3c4793a4147b46c7fba4458cf8da3d4a46c7d236ff23c46d4acf51b5c24445926df1ae8f5891d46c488e542c4423e6621491274d6df3a55633c88898c45ca59e3a275ae0ea93648ec29eabc45568dc4c4748ec943967f11b3935415112f4c99b9ad46bf0f651a36146bb14647bac7bb985fd5d3f4dcd612acd20a9d2368517a82b0656a7226274918296272a1e09155d3e3a12a1a53a8f049a15725892a29e9fc144f4f6cf4e9c6222ac15667a78b92ae7f6b0a720a93a79ec9fa228ea2e5e91daf93f55d5c2ae9ea3833aaceb9ba3d82123050bfab8ce22d1eb112e4a94e0ce8fa3af42468a47a95d210548aac4bae42fd224baf44992e4ad472a2a395522b1202444cf958bda3a5412b67cd5622ac89b3e2226f3982a75beb3)
(br 130
(k 9 13 0x2226faacbb2233722231dd22adbf5b0e9444df5597743063c0460a22e5518c73d8834748891160c055617aab2e488b1d771f38c9ca664964e0914a966a50712cd2e57916b1749274cca0abaa2c7cff60cac4a97a68893728d1116e551860c5428ef7396388312b579ac478c774946cf93847a2c80af428cc180b449c9163a556c729e579822ac5e92aaf74cac31c8f52847abd82215392229ca2d46e5998b32f4c7059a4d5b9ca2dbf131465c8df45d2b4592745c60cad2a14b1111ec17292f23cadb7c5288f11ec113adfadc9d66eb07722d7e26aa4a3c7731e3e718539c70d14944d1e295c6c70a4cdca9d0d1e7194ebd9c874a943a54a3a5629304aa157eab0935f9c6af11f608eb42a9e563a45194b1f38c4a8c15ea9d7614647d4a7713a45546bf182a717a3a9164dd56538914453a2149d52a3dca22c5391641116245ca47d25af1b)
(k 9 14 0x236e50b360c745f92a8b8bf04f45e5e8f72966c918e2ed7a29cd71ae53a1486a3e362bcb927444e2a42af464976a0a8e21cbd91a55be254598bb90a95d2ed08daae2225ca72bd8222c972bdd225caf2adbe17258bac9f89593849d2b434fdd71112a58ba4a18af95b7e1a28c25626af2943a423506cd95a26ab638a713548a1e286b19ca3c214959489d11ea5255571115e2554e55b05a211345835abca79591355b0425d2795ba422e26106af2ae56df272958a38f848a8d7e47c57a6a7137d1e6b8d743d4f1b5ebfc729a2638bb5e85055667a942268f48af6720eb39a7223ca321e44e733572a7449d664cd27558939ad1e49d469522639495272939ad1e44cff47c4598ecf51a962211eaf28cab0b33ac742572f7f8a72bca391a3a1468d25443e26919aaf463966176a70e6b328d2ac91224e91a244ab235ca49ceb45d2b1160888a54ab2cc95a2631d46c928a1065faacb39aa75bf01))))
(br 70
(br 154
(br 116
(k 8 13 0x31e2a93cac6ba5699a2a2f419d72c722e73130a515631d42b9958539dcbf4885894248d24539b5af1b035916bd89a569388fa570547482957119983bb1c959ae8eaf636ff0a32bd426088a9bf2b2fd16266ab0bf99a8c9588389abd7b0123649d3f20245656af0af95c6d2a40457c9d1b5e8ab2bc45521338cf57a858efb20229f0153845983012e480a3c5293958867559dc13360aaca13a8a52ae028989850a8e672443c8a133c05f6147015f8a319c82a2ac114a8b14f1b6b88b29431e0a45a8433a6619dfe3f9be5faae5703)
(k 9 14 0x81c745e8ab2bc63a84b17d866ac444a8607150952c4fe579132fe070d1c68981cd627f6b9ca35c3b8c7b0bec2bec3139cc14758a744c75afe06435f634468a06cf2f6020e535e275148431c060a29cbf35c3354e3957e6bc14899ae1c57f030a6539423367a285514851268bee3611d38a02639015ea3c5ea9c22afb63a2480b4672a31035395e206a72bd0e2e457bee52172a714347e662ed06a514e5f912af829131a263c7c938d131e3f6b24e8fc048dbed031031126b96d4a40d724e92b18f433ed9aff55881a9caf1035395e870d14e95e2bdf729080d2e0653d4b7dc5c3356243d721ecfb4dc9d528c73955f0511d8da064ddca0cd68a06673952e404e557aad1e3ec3354e4797f031f72923e4ce2623cd72fdfe23cbf819f6ab11e6b847a94922fd163459b0551c4420c51af4b925255a861a88886911479431321a50cac4461abf818772262c61e8f23e2be2683122bf828a528422e2614a57a56568322e81a3c958ff23c22cbb45529dc519034eafe02df2262ae3a1571f17ad711250c4ce38a8b909ba268f72aae223952b0b92acd61dd424451d47c4c11ea32862a88b5e0646cd710f418d64a542284b96bcac5c8a3358b96b94225ea1a23331425c91e93a788197311448ab0d21a6c238a3c8918ea10a163ae673130a32ac3baee66446561dc90aa2898dc7e0a1c6a10eb4788b2f5c6af23e6b8eb47a8ca1a3e6f91740c93a071347d0e49cbb37d0335868a068f51aae02c1))
(br 161
(k 9 15 0x68bfc68c1c3b5d2254bd83c8446d7a4e5a24acc1074a0e56c7182d17fc742aafb63819aff55a9421e1f556895d071c841fe7e57c6df61572b7fcf4264ab9582bd56fb90d552b111922ae2246cab76a528b91d13f8ed948e9235dd157a1d70f51488d549f8609473f59dd71d68864a3b452aa8ea24445f6d1222e363c24a28519be60b2488a8b2b0c9a2c5d2a22251a95a210fa9d557b0104cafcb1146bd0a33a5fe28ce976b1c248e217e58c8cc94c9d3653a851b44958af28e3a28d76bd1764789d285be14e810738ea854655a28a321ea710f53ae48ea848e9f676c6c0f635a9d426888f2fc47a8c5da1ea75ec24638b968a750a46d091298492925683942e9444ab5525e324ed9091b98dd40e2bb5e91b37c919fea364d152b0d10647d0f5392f4795159d7e0a364875a8e530d132544a797f31518a360c745463a9493114f4b2fc63c4d2b23a95d9d57117f91709997a530913213223ceac94a5470d7d848546bd44602e527e8d91ba290720e80a8c86a362fd56df1067d9591774583b064248471a373d1be60977458b92128471264e9176aca8ac195858bfc4e5fe44d1fa88ff3aa8c7f94b1b11e2454e5f9622252b52c441cd5e3ed2b558a32567dabd2a4e54f24e8dd851e2ad391567fc7512c17292744d0720241e671711f15e5fc9ea63ee7f5114f0f38c5461a46e921571d1bf29b391d0e258983299f9272731ba9894a7274ac474c0438d5e7130656ff5e80479d582ab3fc9c669274cd1e53888ccdc6970f629e570f08f338bf23a72a3ce6294ab11e4c90aa73fc6c46e3a0679fc754266a8da305)
(br 147
(k 9 16 0x82a02bd2027db44344bd40e02869ae31cd140d0d8990d25447af44350548a02d17d86ba26719ac728e386a067b3ac828af86bed332f23a47c2c69294bee2a16126662a4c5476a5355474476068bcf6122bc992c445d1e7197ec94744aea29cbb61a22f3d1ca68ca44885ea3d623ed2b0ef0d50ce41a2fb9f913176fb8191d86d460b1b103769038e91f38c14271d9692fb8a8fb2066892b550fb38d8e5ec56121f6952aca312ac91a297c7602584899ae485f68fd4490a3a3ee72345da40d2b272fb47dfe7511e6bc3c484ee51559256ff4a92b638ab68a860ac111f44e1231d1f18e8bc4e0a4152b45e0247c57c4d2b242a889d80afe1adf04062f3d4754a43486bb486ca44adfe80c76aa15e58bee2a1125fd5463a0686d443fd627512a2be1aa182ba42bdca8a84c4af72a1aff9490d4562e254e540c4aa8c72abd3220685294952265f9ae47b9423e068a81fd039ba3dca1fee54ac5fc0eaa4923e95a068ab34868d125602e3558832fc95c3c1a35d8fb3444dca63a0686d460b11)
(br 175
(br 130
(k 8 14 0x99c4c509af2b10311ec7518fb3ac819ad3244cfb25634503899f6c1498d11a2c1768c723ad14854b2f0e39f8bb3ee422529ea932b8788bd14436533f0bb9f8a79bc85d7070eb9b890cfd378387faf50d89b7c4acc78a8c745c5c9fe63a532b9992b81ba418337296424fe524a486c76a241d5b4dc4dda286a444860ebb08b6897ee5a28e54ac8e8a195ba45092272853cadfe99a4c6c75a366b82c4a57294eeb46e6e2f51b83883c844994b171fe1de8b1b7d8a71fe990a145c1c22d4a5088357ba431c9d419425cb065739)
(k 9 15 0x14584a1a8aaf49329451503808e531d038a85fc0c579cafb26299869031cb0920715202a4a630db2b2420690d54e522690d160220e29c737da3e3962745849134ad030e557bee1a27e95c1c23d63038ad6420e9ca631515f0d27aa2c24609456fa0f010e3ab84c5f7154363628b016f9394f60f716483a67a1772f37c2857707a2c243a54a728c141cdfa2c047d9d2839bf0d20240cfb609d26f875a9c75a56b183c56b3171314e62a8d909434989079cc56caff07d91f03146c78a91346c748e93bc0e423a495c1cdf2429cc6e1a2570d2629cc55fe28afb43c11eb1286071505fb24bb81c2437e568d842c6ca32bdf70d97bb423e5fbae5e6f8bf38c39aab1f44e3644c86ce486b7c86ba48989595c6dfe28c868e584cbc8aba4146d1768579432b38e2b1b7d8254d1aa8df2ee8b091a2ed0df959f651d3f4e5d70d2426087d9d72153812eb27faf41cd829521a74a2d622144fd465da54908be43a2d431583ca447dd64dce38d939256df1132fccd95c6c5ea1a95ba5fe304898a595b7c99a2ae9808a335c6fa3697c4c2663613cab608a56fcae0605cc0ceebb0909a2bf1a28f7588b17a68a3e362fc8f4351b81a8c2ee5618cbb8d885344bd75a9c37c818b88f4e6061473968a960f1d))
(k 9 14 0x2366f9371832b3ee5e14aed74c0d0712b27303206c92cabd9785e9cc71aec74a0f0391c048da427f814aed74cc45fa0e6fd16464f43950e39532c928ab2af49b90744e0663bb65f091398d8e941cdf959fe28c5797e2bd7adf0fb5e8fb35ddb1b1033b68b0791c34346361f6c72268db45fe14568bb60e264a2aab1b37ca29a30784844dfedf0b93a92a424b942c1e1b2905ebfc89c0c80a0614eff72a665e146e5404396266bc0d82256ff0a135ca72fe5655c95d1e27038d8ff227034049597f0d6f8a111b3ad470d1464e4992154e46c8b52c0c5194ad183c740ab958a32adf6c70ab5cc3429d0e4c89b86b95a9c8f23abf55c0d0a077748d64dd1f035282c50e949035595509256a509995b352a4a49483397f2b55bfc52c049592b4363b0372c4441c63becd710d2f6a7139c868cf483d65118f91b3ec5dc1c46c719cb118f8e383ccc6f9cb379088dcfc2f5be8dccc83a1b398e8df3a47d90d182e589ce43966e99c442ed2a3ae1a43da3071f68f97a639a247e7f1b9483ae0e7d9cce30915884797ea329dfebd11f44cfb4b946878cd8db4487a6e2ee3e2f67b89889a4cff7db943462646cbb71b1c46e6e23c8ec6e2612713177117dc0e5f05)))))
(br 147
(br 56
(br 76
(k 8 13 0x11740c97864cbc324e597ca5f61cb297fc3435e1a7f91b7289549459b95930916a72886aaaa2cbd93010a8c34d1395fe167254ae061d44365eb580c7416655c0e4a19280cb48495f554a880c5c80acc6bc3446daf035a88ea3c89abc4ae0675accb172c448d90246e464c4cd11146ecb2d2033d4a88ea0295b7c28d231ba29ca3952b47446ecab0d1c17e9db0a04396c31192be40ab9fc76a23967a2cc5e966af9c9014ace5a285e98e86a8c3588f21acc48abc2be4aabac886ca49592b819cb3d11b689514061a72d147da57397f8d743c59b94668cd869cb390d78692b68c962305)
(br 81
(k 8 12 0x3444460257e36405d6771053e6724143452abd808df2bf1b20657e1a7c9ec3faacef1308144880a0b1f68901344f9101869f3131094151d60c0d56224d11437c95c44df2af1f2a1c7636435d68f1016891d13f54d23052a674c057a12264a3b1b7c90124aa7c7606bf20a254829de1a26a8e9d4cf416061425893b391424ec95f2d71f29089d46e1a51c74d3e6a07f82c0c74a0b351766bc84648c9978c9928879cc342eec213c7f23e4a2c49d9cbe6be0f948b44809294d4ea3e53564b1d5efb)
(k 9 14 0x17e7520282af4b1162af103425025888982b044062e1627f2be1a2127f81ad44151147606869f243445d5360c157a850599d60a394fb2265fbe59226b0124af918e46cfb47c157a3b505167111da1673524a3ab460ac10d1828c7889f2cd1013e6265f9390c137e6b513e49c885a8c960abd55a4466885415723ad6220672a3c1ee06d72cd6a2e4b120659ad5d223b03404484e5949dafb085559630560a5c425da19ed7888eb46c47976df25640d0d5dba482b05621ec8f11e570d732a56e920284a0ac11f247b7d6626aaa9547fcb496aab0925623d226b9771b0575997e2450147b7d563e426b598083abec7da566b82b04829014adf2df0accd602589014ae0ae912d123352e8accb4b4cd55534872a3cbf38d2b58c455e9510d0ea58cd60a345da0eaaf1f6b17c82be0a769397c8e5434f958a3e360eb292c4639a2ed18e4d48f1bd6705609013b46387b3ad6705095aad064788bcad664ac8fc057ef96f8b324aaa9179aa0aaf2043ad1eb1082cad5e415667b1a2959c637d664057e495554d50541aae229d103479033e5f61f7171f6953e420ac13a5f6c70af7d9d6b3298102df3a6033509786bb4609d31d090a0cb36fbe42bc57d65d24856118e4ad6583059587dc34819f3090769f282c7cff5591d47c6c64892d4521565da23a999d60ac10878d8973d91f0e6577d8754a576e90b53d90575976df3b89ac3489be464b05c6a1)))
(br 63
(k 9 15 0xa5274bf14a8916a52a541dd4a5584197eab0ee34506a588a14418f920abd5f88dbe52a3e50547c95a0d4a20c86895925f2bf4eb7c35c831dc3bad52e256af1066b8ee2989ac347595ac52a20441912bd24281a2e4050595a554ae91061da82b1df6344bd718890e52f512689ac89a0a83558899dcd738c58bed2e3ec3ad2b8288dc55057dac42026b899c62568bac4949d5f6af4a880a566b222e335c7d8d155a0d3ac10fb4189d5f8771d6835287da1c952fd6a274ac8d125ee544897c0497b952afb11595a36455f644895c052ae310d8085a92b117cafd5e1a2914041c6899f6d1339132fe36770899dc6b72a24446c61d53a3e5be8355a641f29980868c063e202649258192518df2891762660264a5480b45f6206893e47d8e94461a7c91b81a55ae41410d758d699a9c0488a261a31d32636f911175a37035f91d15b4cc044a50243532d723e4e50189aac81a3ebb09980a3eeb12a52852a2495af8891d295a48d124af91ae7f9930d4cbeceea31466f93a808a32229d7c87cb5c435325297a7cc069615e4ec34e513af938c27627033d8869f27291181cdcdf5587ca0b43162299039e97f1338c2835f8191d0ea649ca2d63abf44df22951d12aa1abe0a4b1f250ce363a067b08ba1a7cd0cbf6f8f941457cb3039baae3626e2ae02d127a8088dcde0ae50cd559722fd3a1cb1158c3488a6f03758a32bc195223aac48ba943e56a3954a9922e4353d22a86ac458c163621ab133451c167221282c0d1774d8c414992c5ca7c8b16888dce44056a58c34d115652962e53b8a0c15392bf2520ae98189920aa563cdc639f272852c95228093d588c76087514a9968a74529ca7c83bac61a334a521a8aa4ab18bb25f68f)
(br 42
(br 81
(k 8 15 0x1f33919f010d13788963c7c5550d979016f87cdad5f1114e5257c8b1a44bb8293980cccaf892be6931b202eb8f9dc86a3a2c275809394745297a3ac06b642505344f921a7cc4c4e66f03559033e47c87ca6f493b9033e5127511f4e9039b881cdd56910f99bc76362028ec350375a3c495f24450520a86af488a4af948840d12b51d2bd8e8812549d1d2bd808912249564afc829562045c992778685f9d505102cf8188f9dc8f444508ee2757e47c95f2d710e4e4c925290a1286cbc9ca6a4e5f31f1d243672ff3b9051d29ccd492a730d272f947827b1c14cbd4892a6f11f509128721a585f24250d979d24d448be6721230d929dc2747cce4ea22b410e98acd4f9488f96b874af6028fa489ca02d10ae35b1d5efb)
(k 9 14 0x1c666a542bd56a50c74ad0671a7412a47cff509dcbf5581dd4a20d3a5552aab88a144e9422ed014ad2a3b89512b4aaac0cd7ccad569d2562032ba18bd3e63ea522640455be656a14187caac245569521a106497ca757e1421ed222449d75c141430d58656f903ba95225852a1247b4ec0566df058acc82a02958bb2c5f6af4a820522b352882b1c82c3437d03416561bdf6b312b4a8a541abc405f68750ba43ece341905598b311f2ce0a8755837880bad0eb3041cd6022c5f62ec7da566b82abd2a10541aac19c6f82acd3a3fc819ff1d0831d66f5995e43b2431c6f4188357847cba831fe77558899ad1f43c1542c1052c055e31c9d22e7cb7e66284a527472a02af0e57c8a580b1c80b7e962bc44dbea52026089aa22c7449c69d3d8a49cc40e6e6fa948191d82882ce51d7ca844460676a0a17e750e358ce5f29d13744df271abe3626a76a742cd4a344f94e99c5094a4e9294d4f98f901719cc4e9424954ac722e94880ba66a1d2b32b874b1c9cc5cd6435c6af7d88e96282a84a50ed2c52a405a29d20210e0ab37585891d60acc8f9661833720ab321bac9b909414f90bf48c0e4a4de220d7036099c3b51143a6eaf059c166a8ba1a7cb7d568f))
(br 81
(k 8 15 0x60a130314b7c91d82c6c86a0aeb10d3e636474d175d0c404d6405053e511222d1ad89ca2301758f94f482b44afac626af9416b6778dc7c81935415118690308f8dbe68e0751f477638af8697b0523657be6726484e9ac6f8cf416234b077224759c89527622ab80c4c46e1a46e0633c8f7cb5c43505192f92230189a061331d206c925e88c05d6bf23e3e4bd7f9414a494ab645529b78911f68e8f24a74a731f1293a992869f23a57aff2522756276947404bb5ecbe9221cd724a9c8ed9791b4e5fe770854bc82b04e9495226b90d9c9928faf868a1b2f1a27cc7c84a2a8297a869397cbfd32fb)
(k 9 17 0x5595e911661e4815aa5415f2b4192b599c69d0d72cd2e2cc90a0ab919a91255562fcb3156834e8ab8da14162830bb5a9dcb34b8b30a633656af4a83b642971017da1c7dacc95966af50ba41bc735983ed921be0ab31da64a1d421ec6f1c6874e9561f6e325e770b95db5d2e0e3418e359a44768b382a843fe5671a369557b0412b66a0d56598ab1d6304f995acc8997e3e656af4a9134ac15ef995a0c7584452a588859ebe656b31d6222f995afd3adf0395015aa042fd1f828892fd6b113250e20c7fad497a852e31c75c44959d67d93c75c3c4be02bf06b3e656405d6df5988d863c16231f12a107116687782bfc4ea22bf17edf559110f695acc7c9fee30f6bf57a644e880c4d5e226af3d8829f3131016f84460313579ae9644d0550d25103668af9b967111f2df558ab23ea10e5829ae1ae48c34e540c72992f989905a1d84398ed3e4cd4153a509568922e415ca81cf47ca0a8f8b126b059bb445794732562e38d9034050d16646dcb052968dc7c4e91172a1a3950d8291d3051180d6c405a222301415ca1ca4ec161b43758d13945093a6731c2849d3398f47072bacca68913334e9338e94b95c4e98e6b0d13e458b94e66384eb1c729ce4a74c7c4e458b2458d0ce62d4b18db8df68f)))))
(br 154
(br 56
(br 81
(k 9 15 0xab48c8e99aa18cd8f8ab5fc6ca5a662ae722d29117f4b0918fce41d57ecd8dc4c04ea055611ec75eccc2fcc6182ab272753b97aeb8f85ece4244974e557330ea13a74a055623cbf5e93967d2c439713a99edf89c0418c7731cbd809ca4e4b7aa272cdd1f1ca66afcd78d92f46c174bd809ca0b93bd3e733389c144cca7ce62621a82b5cbf1bea19294162207b22cee394c722e9e752f67313a588ea3e0d6c789ccd562fca1a229cc7dd6089749424e4cd47c4c395393bc7c7c97abf20ad78dbfc88a3622452d3751c8ed3cea1827b0ea8baf8b98287f559dc768ea5891b1dcb24e4e5273054045ec75828f898650ca8711d8d9d27524b5f24a8dc148693a8db3dae53c49cdd7325e3951d9ea62474d7929254466e6b1164455657e37135fc0ca78bd9786f21c7f9f93f8f91b0e55cca44063e3faac4892abd20881d3c9ca222f636ff47c46d298685aa1c2eaad2988cfcae24b1347c3949e40cff2109c9951e1fc8f3fd1268c6ebe09e63d2c639a3393355efb)
(k 9 14 0x3ac4e60b3311675c3c0aa911228b29e99a72675581d6a277508ed3e4b14ec0c4e4fb11d89c0dda0d7589fcc72bc89c0e1a3941cdaea292266d44588ee449c7398289d1a2952aca128a9899ab17cc6c2fd56122ab5c96a2cc819163fe5a2ecd78daad2a2ac55966579a53a10f3355e952e44e50f40ceb5992945c87a370557a74206ab19a9740ad487a3643d398291b7d9052adfe35c878cf4f1ae7295d3381ac51f1123a2cc5e957134845a875509571d818898915588f38cacabd2abd0734a90f40d42c98091b404ab92b97933a78af44d2c8f9338993395a5c1571f9992b35e36732361269189a43031666ba0221e8335cb328656266ab2bc40d56892c4599729d286273982b04266815096a266955e8b7aacb90ab4bc7c23d162f55e2acb90eea163c4c285ae2c4a19cc6e0a2c4af256ab0af222ab638ab5eccc3f95e6698e2557b1b7f863a565dc45010b54b95e12b115dc8448857cad2a1272b50c6df6445171d4958934bacc8ba56498bb236d720b2b4aac42451245d1346c7fcad2a22645e9f394c4912726722f014797eab10595843956ed176b1172489d499c14eea181ba4958b1202af2e446ca6a1898324bb4aac42027b22e261ec8b95a84ee20a95aac7ca263e656a110555a263b4f995a7506202952f42f55e227034056a44d3d2aceb5899450962774790f077898a121e951023aa765701093a589d0ca919c9d7051221622767b4b89845922cf24e9e2ac5597b471165653acf95c0d6646c222915593b030ab275230512b45d130d3114ec057edf))
(br 63
(br 96
(k 7 12 0x47413b1328c9588dc451a2a751ca44ce93aca48da3e959467488f1ca8989aac8e91f44ce38aaf49ba3ea19ae08d9cdcb377590f46c87a2431cbd4893a2f5133989847d0f418ee9ba4445556890735891557a548da1e9ca76570503ae0a95539562ac5387b23d5689274d22748ba55921468f254ea0baa711355a4498855aca557b01)
(k 9 16 0x75cad034ea9c25d024894a19c914eae420b2b40d4e5a94a9512a12b759cc7dc0d3a44d0552a248ba262761e544e511358a7472cde0644d4b18e19317a5bed0f21e0cd9caae3e52e2eeb11da89cab1897a8f134e91741472aae6f03888b50bd35d2a5f857a449582d8c3c8d74a94b7c87914a5ea55132fe062e472a945254a57a460b3714ac9172224bf4887568a74b08f92e8af888d19c94316181cdd7a1f77541488cf4bf6b881c4e4ab18da3c5d99a3ecea40cfb404891f6d12068984493b037dd84920bd75c047297e89c0c72a02fb2e85dbe45f861478b13b9d46893750c72c4c729925dbec81a1a82b5ec2491ca6b8613460a1ca8e9af13818d7112e50ee757d91d162e514ebb7c976360fb47d1358a3c589135c9dc8fa267da0244da29d11347e422960214afb1f31368a2672077226371321afb1a305112208fb44cd75888eafcacbecd725f1340c0e4a47d1305faaccf7cc6c4fd02112ab7c9a2193294152afb25e6b9f61ca8ecbc5599f47898ab9bc0e22a3052c06262031f1f280cacee40d722748983fd2b0195a950624b0320b1b47d4317a52d37818a52c60a80c4d1e08b669055ea4440d01409014aa8c479f282ac480895c0e4a40495a06eb88a757edf03a94a9117a35d2b4aac63624689844c4e42bd08190a960217a45c4c48cac44e9622d7a2255637e572d18e204b114e5b37d7b1b7f93f46c15f2b8a88990a7e14a58cae369531df615691404a712a2c51e9e93f3b912fb172405474793940455d1cee14b0144c4c48cf64fd76295168db5c4b92629512202a5126b14acac33522538bd5192b58afe06e9))
(br 96
(k 8 12 0x43c5385094e6d6bc6c578af8d89d87cac23c8631cdf358af37d3911e8999c4c639331429c912c7478950eab54e55e2549d6f8bb1224a8eaaf26644e968f077a5a565db7e2e22695a741428b89b1c25c8b95976e387c043594e2ed1b6b85196a952847722428cca9c94b2c33351d6a2849d2ad128f898ab29e57031464aa0a9b9432871b5390346dae718971d2ab2bc2bd0fa18af0f70f80a9e562bc244eea3202a10753b93a50ce43b8b0a051e71ad431d5631c474ee6b91e33c0d4616c9d4ba2626ff)
(br 116
(k 7 11 0x11f0af99cac589be4ac8999c4c0ee755c85da569558913515431b25631e665a9330a36395f135ec0437c50b1c44d1d80af6660df5595e95102bd8dbfc7fa5e2432f2434319e7e519212f5762e43aa858e23c8918ea125463a44448774aaee36fb1be2846b15657d46509de2651c97aedf628dae4cc898677dd1d1e5f8811dc6697a892fd4f03)
(k 9 15 0x2d489172910c93c8a3b35565985d92e815aa5425c97c0caf8991f75880a9cb920a81a25fe9d11f75858a750599a1e0ce45a6ea11d62c6269d818b52246687c9f6819d6b132a44879d62a91626eff44c80bad5e950eb5894b43c226267fccc7d97f032b699a3eeb34a7622254334ceb50894de0a66a4448a9c20ad148abc22caf3a90f22caf4a83987382a066548ac47da0609e63bee1a40dda52c649c7137c8d7514b921ecd272344ba9182a84449c664889488e3509a220b3d3447cb8d629d8da3c8aa0680a42205123eda2202fb4547dc4ec2267131d689c042f5d6ff26e89c0c40642fb2e8fb0bfa59f6122f999c4c11f3389913978d79f86b9ca6b29e6f039288fa268f22668a742267da3ceaa112f7d8b1beceb8f85c9943a97a7789a447d8ab33d2f156ff898fb3fe3e899c9053ac8f91f75bfc225562fd05404ffa58811570120272c1455be6671323a979ae4bd4789a6f0323e4165e2547fa267efb8892f11250bfc72922254917c8917fc7c39475829fe0ee32d8440cf45a90e4e9928989872c15039b83259af91cb058fa3c1d8f940e6e1768299af9ad9053fe86a71025c8958293f51d5381b5c5086ba84a74095b47cbb2847729d221ae5d9dd2a17220475669234729d1f28ea595c205a35f478336b6b1c7c8f91322a66baebe8f1f2ff44bee36a30a35c897172b0a028f5a84ad66971053e4ea8f58888a1a7720c3b87cac4ca8f256b3488831628f2cc0d28f20cb388a033d0f94183c8d70159cac8292b7ca0288afd3a0c248840c056a3e5625d2064062e8d91b898f928644d670128f0d95d848097e9b8eb8f8274b5a5c0626262f90b389a6301156ff95c452adf)))))
(br 63
(br 161
(br 149
(k 7 13 0x416434b14a4e9054abac415c70f12a558d1528ce20aa57290f3ad3a85096c46c6446962547ca9e1e0e5255ff111f70d12b011fe3993b0575a643ad3f888689ca18c994ac45fe394bd12d4c8bb6497a958093f2c69fa3f211214abad0f82b042f60217a4ad2c5e92b637fa42e913f8891d1624ac44e97f85da5421642a7132bf7c8d729c6b94f391224994a4aaee0b1b0485568309d26556bf7c8a525602df)
(k 9 16 0x2eceb2967d97675c8c729a3131761ca68a3dd70f0e548486a13232131f5d9be38e1e1a32f3fc5397f230994164a4951f0f7587c9a28f1fe7ca0aa70df7cafc2f496a72e54794e3fdae1febd3967a1caf95f93e375304791d4497e9091d405a220247a8df34b8984ac8496844a5642146897c9a34b7d9211a272cbc23e3aff17a728e55f86b20276a3a88a3da31f7588f2ec2c51eeb878689f44161a28d0572a244268239471c36225060a9510927aff1119cc15ca4161a8f0518ff5aa55ae176f924282b0482a654e434f934444c4c72cf4222e54e53a6fc151f538d98c2ed1b4a874aed1b5e8a320c394c92f5464cafc2663a21ed13962224a60af646a77591f044a9c90a957a14aa72fdca5151d68c6e0a0a35dc8c649a214b057185ac74c923a995fc6df2068c75d63a636a7236d738dfe44482a24e30a75d99238d2b0d13d518a738e36f91324a499869214f63648444a7b1b82b9451929183059088388a36d17dcfca59565d8bf38d1117a10aa723da24aa963612a6b94e35d2cab2ee0213247d2cab2ec5f976df162539c6474c9264df5fc6df218274c8460d2c304e99e8c172cfc4f66232490be47294b05a2c6df7170296028915e529ad1b0e946d12ab89901718ed0ed445224a875394954cabc7693a4c91b44aac4863612a9988a95f6c7))
(br 129
(k 8 14 0x2725651172c951b06891172c955675a36a70729928e9ae4a3ae468d84e9326b979211ca64c944c9571146e6ebf10d8e923749234de2209d13abf9fa6e6b92a36d7146748a32228f282426233f9281d4999fa8e461dab9105b7a7ea72c6361014ca9c88ae492a0ab197bec23b5f1116bd4c474d7afd064a54d479897754d5723b479c8e937c6fc842fe82254a5888d782c6e6e14a4e9ac5e94a4eae48f2aa9c8a58ec6c39562fb97c4c6b94e5f84eb3c4e94a29cbf42aae221dc55afdbe2e4bd12ab11ae2aceea5748e51aea5162950d65895677156bf2360d64761ae523ac90a2d788a9d332b)
(k 9 16 0x11f43c9ba1e43472c445e9a2729322f48f2664a396226fc244c90d6fa72888869ca991caa509997af4ef018fbac9b97e0bf5ea8c5fcbd1126edf7588eaf4e5435fe14626e8b23e7b4cc441de3e4357edf7c8445d6731ca638a35ece4539c6bb80c8c8fa1e4350f6f90f23e8eb0475a1f110bf2556a52b7c52a22e98088ecbce91563ae5e43cf7111113a54a4455622ceb3bb7dff2b156394f91f2cd458f99582659aaf08b4c8416728b47a949ba7244aaeab6384065a90c442030d4ae5a90ba44344c91e51af5ff39a5882c9480a0ac1879051054054ac7484475015196b0d0a54584a9d2a580cadbf1311e6b90d898df758d718e68c7d1323a1d69588cadfe26e245c6899d229c892fe3e29c224a2a56baf4c713747a3ed12be47cbf35ce39f83ba22919bc360a0b1959392162677042c4d054492ae320a42a9c4b5058f9059b9c64dc988919ba153989a3c84a628e92b399372232b6fafdf31b22686a0a48484a0ad1075a66123ae0ae59790505a93a4cca612e5040a8c992c65282c364a4844cb1dd22ec4cbac97a6e9fc84a3a6e28e7f0d2464de424de5a9fbe4264955788955b1e222ec3ae232b1477693f88a0b0d15e55976c7146588855384ccac5dcb52a2450944be428cb17c885255da82b4636fb)))
(br 130
(k 8 15 0x17e7312233a1c508e5588ce8f11b4391b47c3c2ad7a5997e3951eeb05ec7d1755966df0f64191e265ca264915e872a56734a8bd255331a2122bd9c873959ca5d12a3953a66c444757a6894b4e5ca4e656ff358951bf591231167895a649521c8da3dc6af0d78da6623d079c8bd909214e5117282f4e535bac728bd33e731ba98bf05ea467218d12671ae879fa8c7290738e424e656598b3ac8b12024ce5687b44e52ce22344e57fa5c43cbf37d622c4a3182af7289fa8c3ed2e3ec8fa599aaf68846d627337ca321e3edca17e56af4a8af2570f37d6693)
(k 9 15 0x23b0d2228eb442228ea52a35f91d3244cc451ee50c94444792f1d8facc2366fa3e1a23eeb1264a91e5fb7d6628cab63bb437ceb2ec47a8c978684b95f1145c3a96216257bacbb88c842be563b6364a5d625c1f55951562af5dc352a2c49ca36a3155888a3768af8ebada23acbb2bc9f8bb908eb2ee1a8ea8d7b070e58692118e5d88f5195f0d5e8e515f0d648a324c2aa8190ba423caf7288f63c2425cc7192af4c8af12e5092abb3ae0e192af23d470d9491b41c9f85db3c8f8dc35da2ec5dad42aeaa2ae4ac73443acc74fd565a84b90e4f0872ae7e5f33d7624445d2b58aed5e9588bec156970e6af888ed2ab116391d5e855ca48ec24aac45a20c15787554475d9d3f51c7451a524b4579471d4cc45ca1f6a32ac88a3a4fe52498eb8f9c69712e47c8e93dd6878eb6fa3c4e57a13255cb622545398e8752d4951064a91ee594abe1aff12d4a87595e51a65ca4b440c5d0d09795acc4cb956a146c72cc1cc97599469564837e2eb5146d10e623e964b9d62d5beb38e875accab0e54888ead4e54c92d4aabc4a91f4751ea35ec040729cd1f1b10e47b7c41cdf959f69758813b11a5b1d0f37d6647d3f4cc27622c719e2f97e47c6c214818ba3619b1d7fb7d5625421c9737d2ab104aa5ccf83890a0dbea15d863c7c8d977070977fbec4b883cfc9e679fed7084c4d567d898a7266d4cc78da3c48e969f93f8dafd46f9)))))))))))
(br 113
(br 93
(br 132
(k 9 16 0x778ef7e84854256bbd6e1556095aef071485df1b21a266811155152a71485df0714577a1afd46ca42041d572a3142cd0ea42c860e060a060725558c1066a42a1292ad77c6c4089f5199a0e64da1643074689095a50bbd6f1d0fd778819287ebbe3e2cc879193d1df078b92510a5ba0440942cd1011669124a81819dea38e83be36a31deb72060873fd0d8e5988da87632cddead11b6389ec6c59c9ddefda0a9414253bbc5390345d223bce643a558202fe770351a44a592921434af8afa8d7f030cd5084ab054e4dbbe36434468ff0324a8ba1a216429f25aa0a528688ccee064f62e9510a528a1668a1909214b5174ed294abbe0ec91564387f21d4a14b1f5b84dad42049151a94388bf48ab64a5053b21c4d92a5a94509b42d5543210956495abf8d8ad28446a2ea504dd1d413a8b79489f9da8c22e8fa948fa7ec63893d0e32d64a5426d2a2bc7528a4da15422dd6b2109da5a9ea559248d3b50d1f52a1e0e24447d4649d1f48d2aa111f5188fa8cea1131f5591b15948c7d0ea57ebe4528ea40c7eb34b27c8f948492d46663bc8f99a909d447d4666a944ce0e8fa568240c4f92a5fbe49391f4a97eef0779d477a56aa92c868e4944950ea52543bd0a5552d4aafc26d4a4aa2e81b3428d72428ab9290f183554ac86862b48d0bf27e061cc9b778ad7ca2e8523e8191f2adde3be2ea50879092187a668d843be4ef8f8ef50e2e959ec44204914fe068f89fa843e52150a143e63e9f8f942a96364cc8bcf48193d8bd0e221f31b43c2454a6393d27aa17cc7dfa18e484e652c7d6f05)
(br 102
(k 8 14 0x58a8c909214751a15938c3562528a749446d4e38c35930710d0819f95643c94504ea192bf1be7643c6d4656886ac44ee1a8aa4ac924a8b8a8a7e771d8389f0a3239412ea1a21c9ba79842366a8688718c5291a4a9ee86a7136519254f9f45f87b4f89b3169e8b88c0c26aa364851ac451b261a1034d90f2f11b45455c85354a8a363c7c486de546062871747ec67f0714aabe22fb11a52a0e13f21039c854252c6c4f853a349ba39199c90327e87114291b24a3bc0c4ce0e4963e9f14a4d8fb46b1d470521a08b88afe061bc8b24a95a3f0517248c453e31cef2070511b458a1539151465395f1b7dcd4639313ec4c50f4f81c451a09fa1cac46525a89161be3703125a888528c7da1e3645b1c9a91ba0bbd4a4ac43a1e53cde4643ec953f0324a22ceb0d0de1d4fa26c839291b45bbd62fd)
(br 92
(k 8 14 0x811d66a52a8c46b04589de2c4a5a28a38ec1c1f65a4868610246a4a21cab4287909ea5f433ca368752a9c529634f8a1c950e7d819434d431497cd65a4d420556c590d3df71111b18e54d151a43d1b087878a73ee368d9a92d4c414e7da1e3735528a51de23697a1e064c66aa713551a5efb88877a952524a47d1b4adf73558bf448440a4252c6d11428c723ea920f211259da5e9fc0c5488763c6d460b133c7c95a0663c6c4ce3e8dcedfb05)
(br 87
(k 8 12 0x13362be44a83ed33a2be58a8d24a24af9a2ac427d45998ef3164a48df6bd08dc15421bc445de7d5891126692be48d10d444fa2547d999f692ac4e2fd2024a5117d8fd445de475f2404b30ea46d0ef93bd4a3ecf922a8ec057aad07d40488becb14a9662228d07d7ea22b17784ac54fb049eb3234d52b015eb04829f23bc3e4ef50a0c7c95a508b141a3482a266626c90a0a899285ec047ea228690790bbc54a1a908a98dc14fab7)
(k 9 14 0xef1bc3f562648519627d88856c95f2bf1257c9822ae22182b17e82f64b0d4551151d6421d46888a92841be067da8d922b4a35888aab4a35ecbc06755d62fd918a3163251fa2f4c92c64b3b037ced9248511589152b57b2f81858bf45e962ad8785abbcf91f68d1f64bdf277b2440cf93ee5e2de4225efb1514bcdef93bd46bd27e819f27e8b577ac6369b1173f8bd5694e32481b043e556ad5f84cd1a93be4464de469564f86f5ec0c4f8ea5589f1bd7aef5188511aa38287cc6d031165a93f90c1c1f24057ab75acbc27d0a568f909ead636ef5b9e47785e9bc5ebbe360929be76c913f4951b4bcdebd81a8c4957a10237af5464fc5e9431b5bc15371d09dc954627ca2a5aef0f2979471d8392d28699a369abec5192f3a956232779643d9473598892c5c7d93c0e224bc98a8692a8c4c65f1b03fd0c978ff2723696bbd5b170ef9689e95b178ec1c979564bd1718b3310f1b16e45ddf2d98896c9496c5e4f117c92f25621e068bcf4439ec819174750b0724e4a86f1665ea2f0f0939857a7f9e88bb1c4dacc4d927474febd97ab42f65eb72321439fc0e3a4751193a8e0227c45acc2c52f599d48faac28735878fb8f8f98da1c44541494fb9695f23e878dc9c77a3e4651fa8a5a29c5f1bc878dcedfa41d2545c5b90a2160e929fb1f10345d0f1b0a8be56e8387f8dc760aa5)))))
(br 87
(br 141
(k 9 14 0x1351830f17a1d4a39a8bd2663b0d1275e94166935868872575f88a12fb24e29499668b14461a1f7290a5266574154856a8c2655b152a429495a668212b4126622cd63bf462846a858e224715e8bd16ea5688d12f48ece4a915268b361e0b73e932126cd7daa442526424fb468fb4ac50d2532c71123e84cce68a224a8a663abd11e5e8895b91d3353249b44ce3345fa544e88f52932509398a8aaa928d294a4a659ac70cd4c873143155bb44ea2f4a4b442658e23cc550d7b3918e6897b1501c57b454587149aa5230518a488bd292c58e9571a222d8a2aaa4cdd0d5ec74e644ca52c41f68ab7226227554353623d6ebd17a415325283ec14a55bb1c498934787d5bb16721a26397b3911e4cc752b256730b7265a25e925294258d67563a8e4e2f4c518b2b3ec5ea44ad54be45e90d2f64619ab1182fd9a8bd4549d8a52664e264ad66bf4aa94b09a08938b166bf45696f0994868ac486a12bf48449e829cc4df214a4c9a327093a4355a090f9ec2622282bd1a33d2bf13111468ad499114cafc1468daac843a8715691a3454a504d14cb363aef)
(br 125
(k 7 12 0x12f1292958e31cf99282964ec77ec245e92727293cbd32129133594d67327093af6032f518c5335fb0d20a4c862a4ebd9282569959b045653282b1c4ae0aa0b35fb151f27ea4a2533f868cd434d12f62a4e43160a5ea7e43072562de8ac2446932cd9b8d14843fccd96a43371627f88d264ab66caec631c55b3466bf4668a350d8e8d09522d564fb166711)
(br 85
(k 8 11 0x3f41332586a1221a99425fa30460c245fa64d188c9c9c9fa4e51d929091097e8bd92c364e066c961afd3045ea1ab795bdc0e3335e85aaf482b456e4751560899c550d1f286c25fa344265de68c9c19ad193cac959f250c8f68cce22ff1157fa1211234507330459d445a457a3e5a2a30ef7fa02c19c868ccc6292b5ebdcef1ee998c59ca4ef9928ef272d125a908c59ca2c315f228ddf27080d9da2116c57ccce2313)
(br 149
(k 9 13 0x41449ca51119a8b20a46845b35633313e58c94444ff828c50ff62c14cd498949f51a09f3eb3562670cd1fed1889297c888b34ea474255a266c453e2228b1fac746880b1c3f622cd529134548aa5e59a87015eab480a3a8a90d202344cd82c3d15978f91a3053be4a49c82b1c93afc4aa0acd8892728282a22c722a50487a860a8690d88b35fa990fd3fe223f652474fd3dcff3a888a544a52b331fa8b468ff3bc4b90f4452afd588aac4449e3b0112788bf53214eff1ee35893d95351278ad652b015eb04469055c942164689d4829623b3e87b92d1244ca096a68bfd0521a3460af749933242829623dcb67d1ee8293e52c94898f9435620eb0d7b91182b450620c891f2405056397a7d0734f8f741526444f9227054ec94809f2b508aab57a992024162a416429391917a4cc35057bb448e92194a22828fa17a82b447d25ca523a82a85061d49923a7faf50544cccd6b7)
(br 157
(k 9 12 0xc143484bf4405822ae737ec8c4760a84863a8e1af7162828d1232bd8a852962ef6689ca2ad12f486a7c3a94225abd11a6f86cfd46434ac8a566bbce7071ee939010bd80b0493a32a3146479014350541ade724050d3e42de1af71015e9a27c9013461aff9789942484a26f92670518ef792863c24638b177c6463c544c9630d7e96c8685ea8cad2645e90d7798e7bade262aea1ab4405eeb708d264b166bf6463f44a4b14156ed120286a5a435199c9398aaf5fe3e42c5decd1625488ccfca0a03638aaf60e9b15a415fa1f2c53360e0fac712e90b44779a2aa8d13bceb1d18e1078ea85a3055b90d21afd0fd305de3fcf90eb0768ce47e8cd83a7d623348487cce626c71de465465690127319475055bb454a3e428cb786bdc4344f55b1568bfc4943e923395184cd3e895bc14246722256e26668c555a2b2951a29160c0428eae4144492271998c54fc62cce2b075e84552780af4489155690541e3a4552780b447eacc92a3a91a7c335fa86a124cd278ebbd326b)
(k 9 14 0x109929fa28c8ab048cbf4669a3111827ea3a4f623337f95707eca458ce525ad877952992c4bd99a3c17ac18c90592dae1e11e5188f304404f949a8eb64148caf4ad306d7391053e57a3bd32528a32b527252523bd01968831d64231cc59ca6711899113f4335faf7152334a94d55a4644d5195e91b01608992728a9524d50d66d6dfb579184649968929222b1265dec112358a3a8891111577c75321a23aa66524dc90cfc528ea4fcce0acd11a33438c84ea43871234759484f9c60ac51fea2ab63fe2a1227162899bfc90d4c8ca5a90dad2354af60e8b21a8e868c65152728aa3b3f3dc455a22a7155ecbdfe2dc4851a2430558929475114cb348ea864e4a990895242979ff538aaf60e4a5052c46688d2f60e7119a4696224b052c57a8f0cd88a525eab43f51119b07948934464a22abd474415a288b365e998788f2b497a228d1de68ac4414753dda24851520a3dd053ace58eb725e889de43d15688828ea0fa3ad3d378ece48acbc3ea1b2563a6487a5a9095215a80cbd258a88f15348a64ad2dc3eaa6a39caf626162cd1093351a335625e9c4222cd3a91a287014557aad1f25888eb1c88b44ea344c794913484404faf75eadc45626495ee4452a1df15688f74557a3bc77a1a43622fd66a66469b))))))
(br 99
(br 82
(k 9 15 0x46c276a3928a323e37031132b71d46d1e5196ef71ee56477a3e91a5b411471d56881c4c2aaa4bbe3acd8d82653b2b52257c2cd233b68d64335a31d92c243de4a2632f8d8ef096a1e86122d192ab4b7848ad24a8dbdc3253923635c751f2f8b91d047bdd3645ce44593622c9b5696f2511d3e92654c6e26f907bc5d0949d1d56823d365194f5bc4e721278ed6c5bcac429a2475329b97c044ce268c8d18e87b23af75b913292a8c75323149b1414ce32a306b89ade721bd1f2dc48a1e992148ea1e48974a2a3af716e47875164c2488b750ce63610f5990f4d98a9916685936a310242d222071d4e50f21240e769159a3c2155d409413087f1ee999cc8568ade4b05202334a3818cd7d8819f623b0977a8c46da32f1f6cd09b309a23bd17133a88da2c7ca0281b445692747d0346ebf092129ca5a8dbec7db150e23c4d4d645ab62e4bc93a5477a8c81a128dc4c878a344ccd84895cbcad81c942cc9b3ca263bd4666c75324cd393348dc4c2de6e99c260b1125628e3628df64588fa36a3236f749ca0a5a505467bc244d62250e82cd3a89f0a9989319a90988c3c93a123ed53011f2879412888b29e8fbee2226a798088d9ac8b50ab50e1d485a3223ea31ce129f061929f684ab6762128dd051126288c3c4c64688c0417d360d230a6cfe4b86113188b3516ad4c9390f722d25514b32b0819291195909444a18fa7c92c3e0afd)
(br 92
(k 8 13 0x5ea3af726a8e97b030306aa75127259491b1ef258ec2422649c73aa9d6120ea9f09faaa4a8b914aa87f2aaef49b460626c29e759082acd4859d5469f7dc4419a8d7d92b18b0f0f77da36520c54fbee22fd1363452621e9b0c5958c599a7e2220c84a4c1ee3e13988bee5627e8192a7dfa2928ec6d0b23a9c85fc6d2f4951f3ec6f48af40fd3ec96068fa161359dc95f69f5182749f99c944be771f06b99c4c4864b0b23a548a19cc6c908972a48da849da0911998732764a25c46a36a968cad6f05)
(br 102
(k 7 11 0x1094448e8750ea4891b3b6490b46d330310b489114690b4cc144f9274cbf41a293828fb6482829cc5592fb2369cc154625e2447db263715048a574123f51978a326c938dc15323ec4551ba0a65faa908bc0e224949894225475a0bf42e90b8e90b3f4fbac8fd3ee471512a3ee2a1ec9b3ee4b114c843c6c24e4d953418d8a94d672fb0efaaa8692c2445d3e4d932495357dc4592ad)
(br 77
(k 8 13 0x2b51115a46d6ef91a23e48da07114555a8d16e2b516485f6c921e222ad8192343d03454878c95495b2f4391b236ef5185bc35ee9925e1f6a923664a64ad43881cbc8dbbd46bd0a3648a310392a5f0512392a5ef74c925344236ef51a0a7ba656e3dc828617badc8188b4790377a8d7a1a24953303206a324af756c742a32f1f243e0a64c6d320c98da644751e77a8d7a0f9649015ea2cd11155091147a655a1330d132c50fa4ca3d2f25a8a90d55e36ef5bc4c4784ac459243d320ea2368aa10ea82a2a992269d5b8899ee99234c925c8da3a92c0c44cea46c555b09)
(k 9 13 0x143305254444ee1a8aa1688a8c436068083254656c95f20f69988afc7c864c3486be6763e6372f0c942d1e5087798a4590341616995988b1034557e7ba6420d7e45af55a20a5ec648d9ee8289981a34498ea4c88192d7aef0ea8297a24ebf4c9a240e4b0b51c7446d5219280b04bd5189ac0d1127645a36f911685c055a0995491d60877982304ef9ca0c12dde85c7485c057aa32762727c9df1b498f93bc9cc1482a74d62ba7ca032f1f282c7c8da16ef51adcfa0998daa47c88b4c88b5eab41debd11d1f3415ea0a4b8d85ea0b1922a4cbbd1641425aa45e94782c66763be16a348c4c42cea20c48c451d468fd23a88a167ec7c48bbd322161be769521c4ed1e7364882a7c8eb04992767310388881b267649d154c892c0e0a915f8fd1fa85b041de95888a30eaa124e8c8738587521c9d9cdde9560b242fe4e17e82a44871114aa0a7385885c445f90f2577880a1c737ea656613a4cc944e88ea82c151a26064b06bb3b7b9d51513a46d430508ea0aa1264c99d877a8cc92849941616735b94545422e4a2fe2a9912a8a88a9744553323949257c8468eb55207250bf9bc562249d4355450d1b4ad1493c541c5f32564a1d5b09)))))
(br 95
(br 141
(k 8 12 0x81a4c4e9528b1f23be3aa3054a4a45be55a8709b93739a4d6a4c8ef15588c0d5a24a9d2542e94e51c0c1cd4e56bbd930913a3bc73538bd5188ebbc8295a2b63b0349ae42054616aa33a91d4455a11147516a728d1a1033bd467512a5491d4a51145ab53211622d52538425033b1d489a4e9951c0c56bbd92cd0265931714f1d868a9435fa474a0a22fd10a474bd51931525330d222215154c993097788caf44557a455334114e24b192770d12b0951b2423516265262654e3248d1d4bd0bd9da4e9951c74a1895a0c46061cc56925514e2469fb0315a2f49951c9c98aa5f22c4a70998194944ca8a931d5ea8ca08a3282996694189aa60a91)
(k 9 15 0x84c9411a4cc8d0b66bf47fa4a44c8bc0423e6aff8888c89f26646cd22a4ae22ff7eccc17a4fccd726689f4fe12425f22adfa25282c244a59afd85884be4a39f24a4264c24a50a66d1e12ef1df338990d46445c45092269dc545597a4551d77ccdfea3088a64b79582a532fd85847c5c779f30910266a65562dc80b045bcace6212ef0c92461a809257ccec166997ec2c77886bf59a434bd3e44451d84932ef48aad47271178c9172ce120a795c641cd930d2561532b5cc144f885166c1648f956c2686093be6122f4f918a8b89d1c8b8918693b3982cd22ab9384cc3462a7d9b1d11315727489724359b2b9287c9ec91a2c7f9194350993aac4a541122589330d415fe153055c88d26454c159b2b7ebdc28264c9e1213249a463a16c358b6ad23a4891d4c91d4688aa4592a323a24d332b978ab2f49d9571d04fc159a2ac8b24f0b488cd958a0902cd1665592785a463a244cd425929921220a812659a414bd5c84260a5ec2d22132cd13e5e855d4502b921277a16918e89d93b42d32cd12746676426169164a8c848917cab64a245092c45ccd4496323fe2a0d73b50c2ce772584b2464842d228155932978932642157220522aba1c7582099acc2c9a91982ae442e2a9a92546449a6aa0cae0acd11949d568591943656ff7e8588b124d3a4f9f4a70fa2cc9f1025b4899a990a33e94343828e4f4124b430b333947374cc2c3fd8210e7fa149d3054e10291095338814353acd4c8ad0999b8a1a149593d5449493a16871d84aac9a9314d62e42e6e27c29f1d66931464fd48aae6609f2c4992ae9e671563e8a7aad9b5795a2e2303))
(br 91
(k 9 15 0x829fb1f172588b982c2c41572358f93bd370720aff20a77868c15fe3e47f9093f676ef20a47511415fe4e482c1e76d135852bbc7f9115c98c5cc84689f241c5cce5df1314a5c93e222a52e5a3053d81730568bfd5733216294fd0bd52be4ff9592144d561a313294fd086a22d158bfc44d3255be52e484b342c1a2b17fcace727276858599a33b1de415a30b84885bbc8ea0220b0b4ee12d10efaba4e4fd0b7faf4fa1052270199a4e831137c89f82a0220ef922701969019390b2acabced2784b454a424ff3f49084fccc4ee3e85cfda3055c85ebfc4b57aef17a8588aaf5ff3f4da8c25614a7f0b926e7ea38eaf40ff139588aa8c3f8959febe738eb460a13a499fc8ea8c64c241a31d82905147135ea9419e7e9b7c9132e4474f92f56a2f50a9b1f286821593099e8c92e42859309909cc899721721f53143536bd8ea8ddf1b0633da362525e9ee5610568cec27e767384886cec28b0547532538589324697b45415a32b0bd9ea3a4756a10a46b443451ebda28bd09f4cbe58a691a2202d127cd6344f61a30513e6897aa985eb26ba6b1f2265a25e96e567d7f9052cc82be4206324ae0a44c95c7602bd232466024ee124951b2332b82b454a1a2ff3f468c2425ca0a4a739596612142c7453cac9f5e84fced1b0a54284b5489d9fe6b4bcada3055c824b1d7c88e9434be02855e9016898c8ea46b30484868517a7391a7d36f7)
(br 89
(k 9 15 0x43c4ca23033dc7da1e3e43a95a87c460609197c350f7bb4487843963254be0611e1333b37c0d46bd27e4061e0dea344606c91463f61e3e525464fd1de6898b1181901464fd7b89284959268a8e33039da94454f90a34be2a88b047ba22c54c9033eca0ab2fd15685c456224af924af721a8a87b9470d3e64b5907ca0286d66767dcbd7a09986a230324af93dc23ca386a2afb6484386f13a4f3d868d449d47c0c4ca222b2917e9cc8095a7e9173f50122e68c651ef7232203194450b689014450b3ed92a352c9c51897a6497216a393826d0b314d192c161e123051e41c4c53460a3bcc50ce314d13ca6e5e991a297ab42648b629a31103bcfd4a24a53cec4da659224e9fc94a8a4e9fce49d8674dcbd7aa30c597b0606324c5304628c55282156abd4dcbc465222a30f48d034d886a069143c9f10f49eb68f62983257bc748e8a35289b27449df2ad1034390f829ee4ec246070551a964a10ead10f4da4ea5888873dc9710ea32069ea421332709985a770351c9414a4acf61e938ef81c45921d4879df111ee55c747b89528e164050f7e90f77a642468ba1d3b8c87b3ee4e0e69528e1612f210e69521ddec960c248789d15624c8768a160613f034248191d97a730513f11519091ef1d10b31477aae0711608819ee205052c52f2b2443dc8ca4b0382a7c82c3dfab9)
(br 85
(k 9 15 0x40c9ca02a31034dab419e06234a54b889c241fe230356852c24328ef52c449fc1546b909fc75a2476064348aa1aff3dd059c90d1134cd3f51c144793e4742451eb186bdc82a5656840ae4992b48f8ec0e4a3fc8f88b7d8a1916d17fccc25667275a32726a2448b4785691e8b4f86894eff11da1848d0484d0c53d44ba7f14e9f5cc0e223ec2060a88a7c3ee230308b95905548459ef251d61a21aff24a8f24a9f81ac5facd14a11e8b08f8191577b45225c851bfc52868c75fef922e23e270122e818939fca380d0d5a14af922c3446899c52a268b47c0c5c90540d4a2070b2b2713bd22a315a26ca524e9147bde4abd11622e063e489204a57b840bdc3dcfe45a94869ee4151d819033dd3ecd4c8cd2e4f93ec7cbfc66a2c869f277c9c6686692a673089d13650d374f4956699d3223c51d334789923d3ecd45c0e22223031fe52a548704cc0dff050970fb5499e7e4fd1623292c144c9171181b341ff058ca1af77eb142aa1128b9ac4606445627b87e9fe222d180c9c8bbdc2733547856c4488ce5de262938ad77c46122328ace5ff0343877c4c7eac47f9a245509445dea3125475465891147447c9477c562703047c96064957af7488889fed11114b8750eb1151bbc9a85f3fe3a3fc6894eef88c0d72c1)
(k 9 13 0xb115aff0ad27df258a6c7ba9428cad81a0e11b42a34569471d8480e6873dc3c42c6c2c8873bc9b56c0e2240c11a7988c3d1b28c4451baa92b43e868582ae4888d18284d61e81c442e9fa40e23054f8818d127e0b111de4151168a151a1de931a2a55a88796cfb22e8b11648c6c878e63f5ee0b70f21e95bdd1b82a648188dbbc45c0dfaad11622dfe7d8832b60621a82a4636a358b348d822ddecd928cd889033348cbfd463bc92c0c84a228e8a98abfc254fe1fc4f622ef45a948a931878ef8d8b122a54cbe069b11b7da62849174d4255369ac0e22cd56b248183799303518c98d84c95b0f40d1b13256bdc324ef8d864cee06a38e84be0282c3c8ba4a262798ea330308f8ebdc8e9ee3de321371d82c6d4a28c0d1399371b42947055c9031370f136f71ee2c516ad11d4565e22c8aa333b9ca8c51917077faf47b9193f57213b46dde9912a2563246d2113b46ce69577b26122529ac3d0306897a5b8792b454fd81cbc8c9de4657aa311143dfa43c4d6770322e32b10bd8c9fa345033dbddfec1))))))))
(br 89
(br 117
(br 111
(k 9 14 0x30642ed1571d0bf5589517e2ba457a49cd44451d49a6c17f1d86aa44c97a122bd17a4ad331d86b14608ab8ea2251440a2a3ad0511055245833558c649481d563356888f9c44a65b275e84a922bd2658a44c5192a89af49594724cea5dca61a13a93162bb0f24e891255766328e2c494cbd769b88bec9e840cecab909271a262c7c629a3130408ead189a968221e89a4c47d7eab23e2044e9d6265d85d62a966a05d39a9418d0a810bf409a29914a34533370c63a8d12fd330d11f5faae3a20493a641cc44d2663af9274cd4c318ea5b893afd330d11f5faae23010812663a2649f7683aa228e94ad112987aed368c87917a86c4d6f0909ea870f127139a95b13e4313e6b9396e27c4f9569110c4f9aca725e4e4779ba4e32254911c44c9462167a3bc9c4f90d87a26b75e8972549113ab7282123379ca3a949294761a991014e4864854ea527e24b51455219b88f26e8ca04ba1c49123e7251d3f20248cde1a936286b44c80880a1a99274d620d0da3c9d7e09560c9c49ca4a189b136c592a32812868b8bd93c357705)
(br 136
(k 8 14 0x12752956d127e93c144aeae9f8d129e870321e156ad275a28288fa8c2763e8f7d8d127f058c855ad455b444357e395151d5a29922e13eb9274fa4ac86afd33059398c498b524f0523f0940d7e0755cc7c81ac4478972763eab2aa81847b9525a1a649368935127534a592163291630d13eb95d9c4578994a4753245caee5e424af21247b24a590942afe260cf3f4bc8f27eab8184551ea3b44bb21329126b987a6c21b2d296acc949890d4c8d155d1d274f8484ceab10d4cc9d7e50c992e52987868aaca1ca50d8f834532a3048b0556132d186a1c2e4ea4353221d19345569f2524a4476870d4c84e9225551d42d0d56bf9fc2c86872a1a990fa13a7d2953305938a1c25058784ca7d0f2fc93a321d45ca166286cfe16b7)
(br 146
(k 9 15 0xa314751a429f18296a431f43c27d8256885263154c93abf25e868ad44d0d9a828d7a64c550d9398afb0ab8e94a648ed0992f4aba8c74274ae5d927353889917eab4d887b0455c74475a2a5326320ab8e94a8f23a9797e9962872a1ca30ad466869f43c1da993266ebf85c0c42855c4c559825ec2e3a0815c93b290ab205831d11e68a963210a4d4b7a5c4c9a9a2344c1948c12dd730f1474f84eaac992f57e2e61f0b76862c74ed28cb7048d458a4a50b68a644f8c52152213f47081a8c754622c855baf61af71322ac99146818e8e56481cd32c9039a4451a06a2bd2071d11e324bd4cca5361571d8c8a1c3c94c4d6e08f55b444c9571d4a42c29972a42c9132518b94a61e2e53e524a32dcc951d7ebd85c241c4812458a02aa068248ae413e815da94214e225ebb4750225e7726c40afd22bd5190b10f4082fa05229b091a89c440e162764ebf0bf2832b4e8134ee9d23c40d02bf48b153213ab913a5cc84435212432b4e8855e9c48e9ae29690bde562161e264a328295a764e812856e21c4d5228f122bf1224286d0a2834ea7c4890a232855c8aec651e18a774ac95c653a9312b3a92b4e92142adc4ad3a4fd0f23d2628ebf55855474b92445ba9c5bcad3e81146428ab48af4379022fe165b95d62a658305)
(br 151
(k 8 14 0x137217da3e8caec4250143901425199db4440cfb5d8e568ac42160276901485f61d49b46612c90812460a1a244ec28180905404fb344bf93901206ed3ec80b44e21f70519309103014751510964a02424eb134daf4818bd8493a22a8e88510a7552962d12128bb251ead0ed424e212b098c84ebb5191f6768df05589011db0542491212955e876c0d0112b7692b37c141be0ac521215d4e5726f82c6526c1072c4cbf828bf23ad180864c05094145e9ca68c74828bf34603273890122705227091015e9a31d25681c55364547bc048090182afc8a91547602d1549152c2a091d60939525230516a4b895d14ce0bf8ed24e54793a0ee37cace70162a644ad3243dda5060226482bb5ee50d1317a47bde12b7)
(k 9 15 0x8993785a071d1495053d8e8a745c45d033d9a889d0494b4464a8a8ea6b177bc649a9371a28f8ec044de1645c3ac7633090611cc971414a60a1ce022fd0f44e122fe1a993e887c044fd2927f274ad3253c145fa1f09409294751343c41533274790520af71418292b80a1a990829ce1ea721e4c49fc86164c45e9423993b214a5eeed17e89886c861f09429514fd0304ecd5625289abdddb1923a5a8ab26a1d63a8f68c04324ed8c8c93b5418f8ab1a28f8ec255a4d52143d192322ac4f93a27d0b2176c2c8e91d1022055735326330315664a6a2ac51a3c4f91ed18ec0464921768ab27e3a276c98c84c956bf10f76a1c769928f2421d65a5163a9f8588f17e855bc248c8b795a1e4a51d4c85bc661248490caddb0560d0c7b901202d1559012c4f71eec9479294149b86897264c667f03068ac49913f3dda2bd868993ee0b2707db2480a0abd57c4c455f626abd8693b264bd80c7d463ed0321e81bb4648c981c649ac044ae6a45c4292247bec23cee3287395a664e62823d26851168ba4633056084ae1a898ed87bdc434b99f8729ee7d2664e8985cd7490a56ed87c156f39)))))
(br 137
(br 111
(k 9 15 0x24286c3c1172b1524458a990975c91948af44458aa52b89d1114d522c12e44d98a992f4d63444c8eac526a8b26a54848c458b4b0d13388ece4a7cd463d048ed2cea4bc9cc44a8c75329b4989dbb41ed3a2a2ed44523351462a33b489114d53b1926a869da14b518eaa59f0327a505354469e4453510d9a9dd2233d3626a4dc544c94a5ec255a1d5292c488a940eb2986a6494a225487529488a466acf9cbec21329a7a3e28a7d2964e18292c0c93cd4679358fa3c92a6a9d24a97a6a4d46b93b1c93c3522097a4c9b12f4ed8ea5a8c0e3a52c4a6769ad3d3d2763d916d110d928d19490d498c74a50d67a6e1e244bd30431d4a3e90c4c9625e9ac389220ee8ca7582116910714e96b56cce9b63a4c29546548528eb5131d2257897cd43a9229b1278683a904919a9ed3acf9cc1418a3aa76221a27d8289118e868b54090d3ac74296754d8952d475968759cc449ba1e18a9d136c79cc15262a47514254c1423d6b1128a888a92466a81678316b32b28a9cb449ca5668854afc3ab461aaf1a2035b460b2725622cbf86b16b29123a9691e33c88a0b396382bc8b9ca5b114761a9b4c89d4ac205524d52b23d36cf1165196a4f49cd0511273354eb443b92649c3bcd5f63151633c8b9591105e4ad9e470fb394db1d4b0113a4662e9a845af4990e2931a29b9489a9d490a9445af52908b26a915ec64296bd9ac36725045cc944d5622e57b191194093a46572ed1da07148af66b0d132464fa2745ba5d722dc813b53729958c51366898a13ad152d04488c50a5a8ae940b3d4b358090d0996292943523233375ea2c17a2f54a8f2066a1dc48afe1b4b1169485baa4912a29986899244a5408975ccac4352b4c89962894d2d455448f678b75ca6e3af7)
(br 123
(br 116
(k 8 14 0x26ec516e3daf41371d4cb1c47553217473b85ecd5294d92d08b5ecd5294755a4e5471234b24e85a5251e6b611294761654ab476917190b59aa5216b354a68e9bb792917a948912966b3925a3066a30652ad0b9a09831da7a3c4b5da8e84790a4b96a2658e9b94c3c495321ed4a12b4a96501136ad5eabc5e9621562466b4f50c47d2e2e11e4daf6122f529296296721030154cd5f64b495c944dca454c753212226d46610f74b1454c5434da1496887244819aaa5dacf)
(k 9 16 0x689ac7b21a80a1e9b1019e9173b632424f910b47bb66242e5a19eed344768a2b3d0f68c6414a911ecbd68c066a0e2871f2729ed0b0af33dda9b94ab417b3580a522dc2f66a94abcd63b476cd5293d84a6128ca3cbf85894cf45e8c9405193090b452425a92b252612168aed0d6204f655881aad1f1dabb044c91746592244993ed9e4649abe5a211e8b1c44792923d3268a6d7a3450108f5ec651d609292f421e854da645c84a50b0f4d94ad118e4a486c751947a2d6e3445791ebd10d4755e991323e5a2cf0ea1168f071458faaf5e8af4c99f6b13294bed4739042994af498bd33d362bcbf09b7c89b76b3cb14e84d81ec831c69e6748b3c418e2bf5584d922ab1194391633d36a563855a4420d629d12b8797e1d4ed57a4d82505470569ac949ee867111652d9e03986a457f0b0568cef919e68b9442bb6522bcbf1da7b122879cb438695619c245f272d0d8e9b2564d8f95fb15322f47b26afb0d14c89b49d395eabc48a3a1ca9b21a915eafc31d224d48ea6b5b3d91d2143dce53647616cf518d12643ea745f9729318e5f8c787a6c5fa8c8b5b9353e49a8bd157291233586845cd49b2dcc57cce452e6b0f085a86a5a4e522c4919ab945149ace481d4426e0741a78c11175150456cc6971d08cc75ca0ab22e73193b66a19f4b7c939136489735117f311292f6976186d1d1f25))
(br 129
(k 9 17 0xce47ae482a76c7182b121a1833b63b244b8a33783ca1260ced1ebd081245d2609de314c147aac31d5a2f5d2608a926d3229460936991199d936bd4790c3154a294729176f4893a4acfb0ce9b0ce4e9ec19c8b7789b2fd8a1a25fd0c8ebbcc50e5489169bb7c95321cb3b14a47ce41c5f62a6764ed372f51845b14ef08b62a3c315224e9ec23cea55863a6cef31533478884cb1c1bd4ac5212425463c88f45af5d208325c4ca3cb73b24a6288f77bec77a2c4e9727b1425c88eb95154953548aad825709595a689c44bb1431c6f9da6e5e146bd3249da82456729918221d733d277192769b779ac099628e3115f84e8c1559253a4df4f43c928c788a8eef338629829d1d288c34b93d855b0463c3cef13215a4c8e291558994dafe8620a265521827d2658b2b1a26089762bec2e4ce2658e9b9789b09917e7da595626536c507d0ce994db1c2e47d8cb051e9326a2d46396af998a321db518e8244ce8f2a2c727426a9d3d88ed3cd146676a39c89d10ec710d31dde0914996c7b54a644e89d3e90e0f6a99da8e5e1432787133a4448b1c76a743949da192f3949d19dde9924e2b458a7449d1955a44ce2b49163a3c3461a1f4914e87ba589d39448cd42729da7c6676a39285c8674e89d5589ea734f51df623c7ba5bbc4a93a157479389d9c876932912e6a209e9d122b91253453ac7a59c622cf)
(br 135
(k 8 13 0x688fa9711e15777c2477bb4d14bb048cba46096e678c11053e9dab749cac4a9424c96a5489924d824e83456e34553055c8cf2969320ab91d2959a30d579ec4b87cb1d5a1f25a9da84ab45798e99978b50c72ddf2d11f220b0d57832be50563a66723b431da29c90b0592876a1257af4434f6cf049c1532c774a6c4e88ea658e424ed415821f260a641edf2d19c8f914a26d9ed1252ed304388d15485ea3c849a329085678cf68c3484b1d36999784dbbc31cc54c982314c1959a2126992153705929051518290580a642e44dc357a26e0b09090c250a579823bd721ed2f67bb5d25b098ba52514a464efa3ce51e262e928f2513652ce56e314494e9306526399c609ec20b393eadd268b)
(br 147
(k 9 13 0xc9344fb2027c8ab23d7a64ab42ac72a0a996884cc359221695a658b1112b6287d9e480cb486c257ae9156216993460a1ca8f09631cbdf62b2fb77b044adf242e0a4ad72b705694a6b0cf808992b5f2aba1a5e2645694a18c92c7d32fb048c164a88c2d1e132a53e44192b5292b424fb055bb1c2644968e8f2d86095abd2948890e993584391e577d886a444890915afb1f2869f51ec90c24ea9444488be53acf111729f24e9151f6e5272f9948c92a2889952b2fe1a993dabc424ae578416aa91325014c867b5c15d9f0121242486a64d1828bd15f3935df22f440b3c275f286945244a52bda29980d6cd62e4508eb291092bd7a35cbd2fd330d0bf86c0415e7d2661b0519e42652424772fe1a19448ab53af93d9251d21a2cf88c06165ac3a5391be463d8c13244e4fa9931d6c86a467c8b9948bd1095eae4a5a395c9e95a4a6731f0bd324ad92c2df6a3)
(br 99
(k 8 12 0x4444da6452862937114cc0445a4a26d32f90c145933050a323e8e30492a64a32ba3efb04393645d2e223246494f52e229986811f4b67c45f614ad11366288897e1699122504d15292f33d414cce48fa5e9723a6494a23e97d051d4caa6032d22292911474c986864b0467ba447d92a37d8c13a6021dea519e3bd4aa32ddf321125858e52830b4c91d324a0a66020d16084d9d4609a2e515ead94a645493692b25f61f460b444da647d8af4cba42dd423ed822a4e54cce60b150c1266163e4569d49915aa57796e42c3a932464ad52bbc132e52b6522b501a0dec5689928aad30592265f36f308649332f1367796f4f1f2648ef2dd330d4b8a10eac12b50516e8594177a64abb262b09)
(k 9 15 0x42c4f4d1304729f2ada18689f56f1f1824c8ad10994a1ac95bbbc4c97a394e90fac18a8fb1925ec065a0eac91d2bd84a3c8eabea3857b78574761623c729a256a222f49923c8792c2c3e672a912eb78f88e9f509404928b71ae9984be57e2b4d739435d6e439473957a410bf489ae72a65de2527b0f94c9da8495c1c5da4950225a849cb25444ca8723d9e21b2f21abf1151329d688bd3461a0574daf51e17a435329b5fc045b9a22a57ef90de45888a3a3e50d4cd6cf63044b61a84af4d6ef04b5dabd478990fa4787d948b796af5df0baba8c26d7a4b5394c92617a64c95113d82b5929b2763253615ca5324934586117b153dbbe123944e6229d0e928d7a6493988c360248423d8b397c8870ea4ca6cef1362f4a5264d61330d1326095d16438e949d5c4050549860cf4d1202ad35884ab448c92a4e1a994dd0c3e848c95393a8991154c9e4264bd4d9de7d358574590ea314a40592ad880c5407964bbe4b09a390107580a0a9b3ed268f1014465a1f3479287ca3c7c8ef84ab4a107c985362127545460a22e577a64a994852ba5111013e672928714a622d120a26b397c9da1c622cf4e9055c8c9126285921db511c426cbfa3bbd33253a46495f49a8f11869ee96af)))))))
(br 129
(br 92
(br 111
(k 7 12 0x92a469ecf2f46b07518abd122cfa79ec162cf2f6461facf88bec8e851cf762a7cea1da2c47b4e93e710f6a96787ba4440a5d7b2b1218e86512e48cae6a549fa48451c95a063af71254d522b18caac2064284a3a5852b294b17e80f74747546bd24a1d6ca2ea8f9aac6333b23288a3a2c47b3a88ea94b19d9569b)
(k 9 15 0x49cf6315275594f859dc245564251d4dca08c34f85a771911d7b91d3c9629b1562ae4e4ee3224cf74d90f474e585b4484a1a20abb908ef2f63a20b0d20b2117a8294f9dc644797a1f53f1d9c843cec388bb4dcbc7d8d114f199d93617b1d396168f0e28591d2167d8ca7e4aa314e45c75095ad4ea9f24227c8f7baae3a244338a7a1cfc51cea8f1354e8a1a058a9f21268a160a790d3d8a23a1d613430ce3d91e19c7b2fd3e3293829254748ea0b3523a27e4b0b3bddac124e2f58a6b8bd3b61e23ca793695a7cacc3e162d4a70aa338f20aaa740cd47d94ebd908b12f4151a7a6e4a106711ed390f63ad4656ed86877936bd246ed848ed272272559ac5c849f72710293ab227562a092742cc56090b84c960ae911730692256a7a88a745d233283ecc45393d2862f35528e50775d9cb2524b651f653a2f355883a4a72ee7b1709fa054fa48c1acc949d8a52054e2ee2f1982bf45d8654387d2760a23cea45cfb29c4790eef314428790f2674390b47a6d4a424ed10e4aceab545d471056091e0f3053da9c3c87938905204791d58221c52917628ea811f4ce1f475518f6bb1da5a8fa4247d2aaacad50f0b4f87499c26e4a5a9e419cca528795a877a1f214c52513617d772f42a1c9ec5c35ce2256d77e9094d8911213ea758b0502b4bd8225e87428c73d89d1e51e13618b4f829d245136d1339d5262d42d51ed109f25cba358674388723cef4291941522c15587d097d3df6670794992220b4f49d3a7b14e52898bf453e5e4267aef4987524c7b4ea143ecd197a1693a3d9f11))
(br 107
(k 8 12 0x24af9414a1a4c74ac4829fa9e833943b7c2e4a992324c892a6b195892549c84c64a792593c2c42c939289f24e336f82b049c89aa469da8e4a17e2049182c95facf1262f4c185824d7e9b11939c2e860ef4593657064a2c5ea6dde26c995f9ac4d982931593a50560888d64e97788722c889052bb5992a657f0b3393b324264aebf51cdc325fa26abd7485fc445fc750b4c864bf42157ae91fa9593624a8ed5e16991f843d6505192fd0a3b3d6b11045ced394d57ae93d84cafc08b9a9311c6236b9fa464951d26492ac676cf1322464a2fc9a8959db3d1684b25470d)
(br 132
(k 9 14 0x9ec5c1175fa7dda82c847ca2282c943d8c99d976324d1868bf55c74416c24f51d568955551d41582415d2276acbe4c9414295571d929250bb92c442fe4ac90d67ba8e67c1455c74e32706f89174a74499768ea8ec1828b0b04918aba394558676df3a4276916f9d29286fd1e86475e8912b49bb05920d18ec94e952c64a2a322fe3a4dc8ed0d822acc717e2fe2b3788898a6e82b044f92747af45e96a4455a4c91541522bf7492714a464ad6491d4790523a815642aa94c9a7ceca795a2f4d14797f4320a2fcd13944cb26b33792c2c2fd3d8e9190bd9ec9c76c858251d1914776c84a0c9dd21cabd0ad0d6bf4cb24132bf64c2d1d9291527a56a94868bb1ee2a92af417b4f5d8bb90bb417e9992b2490c765e13f928c93990f6112aa0931a3895294399d525a1b1c42d0e2fc8f558ab1ac9342d333788bbc8e91504faf6772117e5157b237491914b21475be18e55cc4326422fe47378891d0bd324c785d0c394c99bd642f53e2f4995fc8c3bcbf2b868c76de0d18ea9616146815d89964cee4a18e751228e977050ad475a223b11494ad63a9415c9363a64778de4350e4767624a8117e77b1d0d4cb24488993a525408579b8438dea32661a47af65e9b)
(br 142
(k 9 15 0x5e93325092bdd8adf1924957a17a6798a68c9495a032f4c8bd1eec56f9cc9d8f79ca5e4ec7b42e865445fc2c5ebde4a8f068af54688841526c51513592b7baf5be4acc9216bf08fa195285b4435b144bd8a68b95330d0df0f776ab4f61ed923052631453d2b62bdc51a0a5f9ee2fd830b4cb1c19ed1a189f91ed115168a32c1929196f8466aec12563063223d5b2514f8c9192a656df7b81d4e568868c66aec11199f90da88d193871ab9df254449aa221ee4b4463254b7d7eab1ee41462bde4a889be0c54ccbc7b8d147ab433e3228cf7858a37787ba3d8a28da32518adfa28a32be979bf2b0a354d3c28e9eef14f4ae5e82d8c264df628a7a56df54897ab4518d182c94df2ad442b4a34164a314ef4c9be7914f92bdd8ea52722665e192528a3409a33b1ca6297e68a64205ee68af64a264f72fc49b45be414f7222bf0d62a57edf558f71ca990752ad6a4cc4437837ce4544df255e932a31564c85aa4c996887ba44850ea82a86932658adf869391ee68ab468c4468942414d13c8ab416a22adef2517e519251455464a933c9254bdee9920a3c9321ad5614f3bcbd4349b7d8e9b)
(br 82
(k 9 13 0x629fa27afd15b019ac5c4f5fb23056a574120ad185c94548929bd3633c8522c9b18e3c916c56f8a2a6cbb0f222e6ac574c8428aa39c831d92a392831d469ed0428d92b118e5dc15fa144a2a04bb14540922c574c646f88533c87978bd33e463f6168b87da171747892a8cad2648c8e985af4446324951185b4422dd244532445be117112231947b166e11ee937c92a226fb44202e944516c52428c9fa88b3d562df3b25677cbc77a575724288d1c4392a465474f1fa2b4acbf51133877cbc77c44fd1550f6324a1dc7eb3ca39192510adf90a33511be8890f9292b26a9dc3c1ee1e959cc95a1637cfb67c8dfa7925e92bdd8f311fa74932679256887717cef27a829ee8f12544482bf4ce3dd1ecf5593920a99232ad2827cc94484815e98ae90cf2ae024e8cf2edcafda282f5d24c9464451e5718a6b1d292bdc829fa324d13164a316230b9b87b1544164a445054c92f415a3511053d919478914e50151a758f27)
(k 9 13 0x203355142ad7e7496f42d622c4bf728b12f5ef251fa92925192fd1925ecbe1a182f72ee0afb13914725304a0925ac875b2bf56221a5897efd6488cc950d5e8752aa92b3e224e440bf42e8a340c945d8bb51d8b11829f45160242dfa45c64c2e4a4943dcbc929ca2157b592167b9cac98684f97e679ac63a1a959ecab0e9aa9412b33792c2e222565f9ac92bdc92c2e0a990acc357a495f221b2f17a439024c8c123d572582b44289da21539494ad6484f9cc5723c4786f51c35624348f0b5478a163a4c23cdf5f888a3da2b106f518ed1f58e17e37a8e1ac93a851b243e4ed445a28f14676872ac62264c34888ed3ed92c74390d44412b371170d88b14888a386b2424d0b338f27bb1c8a8c7429154342fe17113ab453242d2f15a51cdc4d62a8c92585a3c22d324e464c949951c357a11546682930e95ed1c74a4a2fdbf350df90a2a3de4aed26ea38d19f8d172c45569b))))))
(br 125
(br 132
(k 9 13 0xcf3dc67c44415a27b90567b7d231464b9be33cbd56a026485ea0b21444828ea40929648815ed45772f0f231d0e13329519d233c56463a1d5a252bb9ec7e222f4971294d8e6bb97bbc27d925d867aed2932505639477b82f67f2317b2117725749471925d92f4b17622cbb2986898e5da1d213a4ce21d473f88c2c7ca0a388a52f4528bb51d7a7948452bdc7b8bd2957705b09493bd0129443602569cabd21a4f5cac910d5ea0abb978c71ca3dc86972a3a3af4565ca2f68e2f4875dbe4608c7a3977050ad2b2993c90e1f290a1b5951b264a0a59ea4abd0b931d0b2ee7f0574c9c3a828cdf91b1c4a4ea329ee4ab0532254a594f4dd8e5567e7588929494639ca5dc7c3067e72c9e0a3dc40a0a88b7ca0a0247d2772b1c445058fa4e10539d14b997aed4a24f3d2528f8bb919414f64e871299b842ca67e2444ee8aa58f95d4364ea3021e7f459194594bdc51502296ba264a1245ca2849186cbd92fd)
(br 147
(k 9 15 0x13b05246564e9202c125ed12b9237ba6474a5e4051e48447c962a8292f1325db7e1abd1422854628c8aab50e1018aab51e5144bcfaa2c34aca4b154cb245e9f23f4f79a85899211ef72ee6afd192ad9767bc962e182565629a8e54d592fd8587eb2430546505fa6fac4608e54ad925e8ab588b1325fa2c4b0af5bf593a62a1f21ccef2beb215ec9479352f4c951c9445c7bcd49aa7614c9a2bd6592fd17a28c99649a32f0bb7c82b8775d9ef595eb7e1a37cc717a68a3c6faac31c8f929fa2adbf351d217a55d65822c4bd17a3ab45be4b0c72ad825e97637da25d21a3dcbb7e8acac33574941282809a22eec315202688bd314bbb0c35be1d27713f2b09f37d8a5dd864a8182a4442dd22c5fa3f4df4bd292c427caca45bebd8693949495a7255b04fd13513f2b85ba60ab9146315be7e880cbc15b6f2b9772524ae918e31c732b9ee19d2f5dbf62e1359092b2ee4ae92026495963976fd858a324492939395fa6fb1cd124a9c9417e9d2505216fb14929fa748c76faee0aa5)
(k 9 14 0xf727e7bba44c962fd13f3de5e13f64976a33de4a12f5dac5fa3e4996fc341d32b5d8993258e494fd3a4a39f8b16fc546797612f1522c63cb69633cbb4dd2f6f86fb3cbb18e5d916339470b9fc44929d242dfa47c92c2d464943391e25a9fd061642d1f82bf58e415be37c3dd3f9abf4749df1713796a7e31cbb7789fb7cbb26e9fa3ec77ec44909ee3ddd231d3f88880a56c72edfb0b98a947ea1a18e24592fd8a8c53f4305fa37d7b151a25ec34ae314bd22a435fac9538ad22ae91299ab7c5292f64bf59e3045da6edf0ed3e64a246c97e85e933236f87eb3cbd0d148a029914280a42c997c3482a6a4a424dfb051bf35958df3f647150ef608f7478ef928c597860a4c2ea0a9919e639ee4055233ce65da9443a5e1cdeec97ec5e8aaf095cb4f7748bb18e1757735176a52c5fa1caa33dc28cf71359faee42e90bb9a931528bb58bf6161d4e52ec58ce43dc51d7aa34dc944bd767b962fd048b157adf869390bb978c560c849ca3e4fc95c7e524e64afd8288fa173f1263aabcc7216a305d5a98a9a94a28c9326ceabb176294cf1d4bb4d833946b529463946752edde2ed8b2d18e1629712e5320a6728e7e4ae9610ec5214a55dbf496897aec96b3d362958a25e58b3dfadf09fc2c2eca33abbe5a0f2a57ecc622b9)))
(br 133
(br 126
(k 9 15 0x5318262c142fca6b113e3a99ec91822574158a0a4ac7bc3593170cf1d562495655051164881829f432472976b23dcc914f72a56c12fe82574e52baaaab25fc362282a643dd5a62a2231cf71ee3dd5a18ab787ca42de7e87c45323dc87b3c86aed629b033d1663977179aa5a31ca2aee4a20335444648c70ee7372a9e31d4f13a9f95d044d4a7cae8227693259390f21ecf2ec80a565661e264cf2b30f9190f7bb1e62a522243ce52ee522eca31772921e2ee6aa50e514d76b124f059290518274cd48797658ca62eb90c98f8991924c8cf4a899749355060a739392526a9d24a09d5b9d481264c9a78a12a4c12e8e72910539ae61e1d50519e810855ca9576d716e35d021827588863c8c2feaa72c9c4da1e6b87172ca43966e98c45325552914f1ce531f4960a2930f404e51ee20b49879275660247dcac7043c3e864969e5263ebb528970a5cdd1f72840a44a2a967ea30a29967e2658ebf3dd9309)
(br 116
(k 9 16 0x256808ab8ea946b9de2e67e9714a5c8a53b63aa30d72e49d88b67a95de35c53c81a2a95dabb27e045d3e7e9945ced0999f9da9b8e8bb6bc547688f5e99e23b37778a7a7cbf26ecf24aef25e96244872745e8a2c8d214750a8aa04b92429197e2f55a808a517e8114aab8ea2c90a5e7e3bc92892a3b6f9da0477ae451642919435ccfd77091094089119ea5518d74b8774ac8f33ce64dc274e72b135504e71705fa569f6096927682246a325146314e69923a92c260b27121495ae48439c9612479214953a2629b2ba92a0ad79490914984c748ebb5051495dc95730f162949da21e8b4843bc9492b3d4a25648c964e434878cf1cd2795c957224690a4abd2469890f90bb6124dc4c8ab60892cdd355159e2658a91099628852057a4d59e9b13208f3990b415e94b4fd372434567a94478910ee47a14a9218cf27c3a94a8f39946214c54bae63af7)
(br 136
(k 8 14 0x5284a96a55a1a9b9f8295a2c78e9af2d43c5a8e5435611caad4c9a219eb523a99346b22457f2707d90814a4cb1c974dcb4a096a8acfc5889b639730f9892d19e4ccfc4dafc2e69f218e92d287210b9a1c3dae4dc3993750d475712121e870f17e22b294869e15c4c99d3657451c550f3f1374a47ba788f15ca32ec974d9553950f43955394c92ed0f39d2e12ef23a21b215d88aa431d26e8fc258e02dd36ef96cc490c7425cbb77c26964742ee9f092e42e4c72ee12879f8a1a3ac72e61eed)
(k 9 14 0x959178cc749bc2484a3a95bb4769196b894a8d2184bbc9a8bd849ae31c8f8ec0427f055c9058483b642588b94760a738781ce12295db2163882a3a6891d76c84529de1331d76cb4308754b89d2e50a47ca7bbce70951890868b96534f13276cc44294a10abd41633097b822ec728cbb528a38ec04ed0a5689daf712e639760eaa51da87519314b5297bc255a28ce543c8ca3a768f743ced21ed182ae45d90587b5c254b55e8b70734ab25de27623cef39b24519eebda283aa8e3a3dcbb276a31467b9cc3a95a5da1e87768a3296972ec731ef3727f1982c2583430bd4a6128e884ab484a3aa35d8a54742fe764d90e294c939c258e26256612874846bac61e2e51d2625ca3b4b077a8e5a29642bb091326965d8998aa42c7176608b96ba3b0f768c7176b935ca3a3a5d9470e73763c241832b1825cd3dae8e85c85c9cda34384c3c2567331d214e92b59453e576903a93a9f5cc85821424e932d718e29932215a2a50da4c89913239a3cac8815fa8c6768a46a211e6513e47b44bf1a33784c9e0a149434aba3bb40e69f33e8a1cd4ba7ae4576521724daf42790b05a38bd4152987c24609224594633d3621b4506797e9b95d450a4ac17a9f33e8b3753ce62fcad88f9b82191639a3cb7b3a6c5f8f65b9410fa5c89e39b051f4fa5c742ac48a12bd4168e0bf27e83059589595a9f1415e8ad60a3c28d4248b3c1564321aa348afe3a26e9f23ccf72c9def25))))
(br 145
(br 126
(k 9 13 0x2827533c358b650d77170b167b7c679014c537434d61925fc34f69916e2ecc7284c53a824546cf21abb5890f3dc3dccf87b1d329b18a255766788b0fa43aa44bcfaa12763a92f28e1a9164886b2451b1c80b3c3593d274c72b30d3dc9c95894cae2a86d1532af2028c9270af37e76cf1ee579bec59b84fe833b192cf1be1ee736499e19cdf2bc338b16fa057717a284cc9c749bf3b23288b3d3a2845dc9c87a223dc5747c30aed0e4459e0f70f4ad3331095988872562e28e333b63a9421e45d766fb3e6a21443b162219c9d13548b7c19e4a6f8fabb58898d65191bf110d6958675dc5d4ab925215a27d83113a85693ab77c8729228b15ead0ad3d8df45b1c28c95a7b04638f935a9624516bf1ee5f99e9b4c826d3245119728da434993289942d942b50e264a8a829b979657b89ba1a4ccbd1f122cf0e693abd4675648b0a0281444e50acc94579467bd166ec91321315159e6137d160caa31caaca56760e6cf4db1c5c850d4130902872b2a0a558e1f34f45d1fa2aed4b09)
(k 9 13 0x4fd0f52c63cbc9fa962644c9ee4f110b98798e45ba46b9361329b63916b71162e426622af35e960c28ad6c9f9accf4da8c0d69f21e9621c5fa7d764dd1118e86ba452d7e578bf1d36f63a1e2b487ba577434d8a52151514a5eaecba8af31cbb97ab45198e29576e90952457adf8cc2449d5a49dbe28cb737c3446ba665e2f44ca44bb6fc9e1a18f31043d0d2f63ab49797a215366badc8e898b1d4adf878c521e9b13e48826d8ea53a8a5936c74cc7487976d72628690dad89ba1b5b3585ac3577278882fd474b37c4a94256aec9785dc3e869b1761ae6e12adf86c9c2f40e66b5ea644ca7696b784be48a9368489b116c12655e30484ba64e49c9391584a8c16e1e458d724ea551adc6b8bb93c448e90f6ba4e08b2ee5abd84ba50242488c9cb70e53145fabe4e6ba12991d22664e276a368a953a24e84af44d8e626d275192757a64399162f47326cd751adc968a32bc5aaee4f110a32edae8e81465dd0d36bd84ba61a11752aec2653645d4b310ea4c97e748cf25e9392f8aa65a31d11611597a644cba4cf4d852ab4e95dc258f0115a6f816e4cbe536c72e49289b5cc761e31c14b172653b2707322dd263c760221c5793e43d2c15a75a1a3b2713a748bd609be10abd5189d31cf62f467ba4df45c641a25f9ce96b703a90ab717aada191917b437483455b290b91cda2bd3e41cea31d92a6e12f7))
(br 123
(k 9 14 0xc182c644149aa3273608a53e5be294399be557ec5c6481ed22df5e893325330d03aafccf9487eca61e24ced2529abf4769624cadc948759a9dadf8689aa027eb1d4b311064b86fc35054f9921be955e90d4c90d274993d9350c97ec6416b6fbe68a5ad59929019ac5c64a6a74892be5323d86895951d7af91561cd7b356fc344c9a2103414d5fa0d6992ac869ee4b054891919e1cd5e18afd4f8515f24b106ab6fc5c7e8993456f0552c9c3a4b749652103297e84895942af41d5d26f87289b24ceb4f5bca49caa2a28756f8755bbb61a24c8129445c929da6755817e9f193f526c127e4865e8f8d19389b0d140a5c830be93a7ade0ab90e6214a73b4ad0b94bb045795139882ca4734da665e26a3058a5bd2c62a32a8a14183592e60a86c9e4a4dcab31c2968b4145caca6a16ebda2c35d2122529322941cd8a99408992066e304a91d49b295570113210acf2d4c54d81d4b742a6c216a2975c854532c5232496a2bd48c35bf1d)
(k 9 13 0x1274a42a311939bf0d0a96f8ad28adf15a27495295bf3d93c5c5ba226f89aa42df26a9e9af11408d7948af35c6badc19e9b98b7e1b0f0c922299639111f288b7e1a1328bb1c2568a8bb7c7493a26adf63c3d4a4346fd155e0c7978c774945315bf178e8a125c9d2226797a950fa358f699117888c54d5be22f1115988b7d2a44455b7d7e222df265d29116e2562223b211763998e55a55be275d2a593c046b87331d5e305112dc88cfc60aec4ca22c78f85c94a3d8c7315331109f5d9118fb0413e9d14a4cabcd6106af67ba439a22b79387498ea50e92de1a1327b2dd8f270bb17673a19351824eade523a4b786b5c3d862a4d8209362a4f2513654bb5d23a51149460ce488c7c274e6a71ae935bae61f0515e529ae1bebb17727176d7408f925ec916264cd61a2ec64abc929824c8a75b992d7948932bc97a7682a958e294b11bf110e924a5d499632909394a4a1272953c15723e43ac445cca4a28b725e522958f050589af29878a55da9c8294520ac75290d4a5ae992229a9112c57218f354454adf8f90f2fca0a229ab7c20a815da7c609764990524d114c848932bf28b2f64abc9395e24eaf37d8a0b199cdf2bce7455d849cde8fc158ea512f3a66a4d6222229f29e9382863977054454a29562b922a434b92957614ec929494a1a5ca4e1e56cbb93b5e2efd))))))))
(br 93
(br 141
(br 107
(br 129
(k 8 11 0x4d4abaa73114a5e8fb4251b3d0872f492c14f62c4bd1130531d0c458be3a52b58484cf4fe28cbd117494feb1388bd22a4563341414a1c444f565546ea14ec12b4db3543cfc54843cfd438484aa1c38a6d62bf22242d2104dd067a24b4174842cf6433b52826e82754ed62136e95ebbc54858becb54a87ea233d4152152905508951f6a924a7da950e474a110aa54583e942810819fa8f090ae475113f93543ad546cf)
(k 9 16 0x13f394bd052c5c52bbe1621282af41754a46c5cef259fc5e8a721690a95de7b1ca3b52a29ced19a4aa4309778a125488ac4769625eba4272e5508894ac145ea0a2c542224b54ac84fe1095eabc76b3d364853526b3f1da82a1f174382c536b717a58a222c49526ddae905bcf57a4f6224f45eba42549b5ac85db0917a76a224455a2c582fb0509753540a2225f3519a48c451afd1624a89b2557a2850a284a717aaf60c16a663046bf54e1da448fd469dd561f647dfaab1f67ea9cc628466a3474af4839fa3bcfd668ef909073f5d2a52ac4448a3f4ef6690f4fdd217b079098d17330efaa9174aed64acefab8fb5843eced90d448f8bd3d9572b05e92aaf12acfb0c5c9aa22468ab29d223b52126a89509294d4ed157114abbe8620a868fb9ad44a08fb9ad242434140872c156e436223ee6a77082c850d20b35aba2c88a0a5f853cd5058f876c165f2b1051fb35a18c1a4c5c4bc74d04b75e8fd17ae99a92f504b7156e976857a34b713d4a9d2ab88bbec60cd55cd4548fd4144ac7cef559621db0b1364ac244d92b055eba4434a0c24fb5e8509b60a1de5faae2219eab13621f2153af5da851fa8290550882a9d7a25562c1282426528889b2f4b12a4a1768cd7eadea6730bd2964286826d7b090854dc3507768b1c5c4368e58e2ecf2132f2133f7dc8c7da0a27694bb421e2afb14afd5493526b530e25b85ac84c62d4fe20a76d45194d50f3f0fb889da951f64fc7f33ddaa90ed9f96e3ec5abb56277868a742452541849254ccee49488c2541a9bf497882db5359fbedca43467bb43f4ea1dd5741053a35337e8b12361b351fa84ca4558a55b943504eb112aa2069255d551034986c75dea3))
(br 77
(br 132
(k 8 14 0xe51d2bd17b0d126408b946898be50343592bf15e09590a1a7c98dbe5f8f9394bd0f96f98c2057f0331ebe21a3a57a7c98cc78786f9213f97ef917a44c167f43282948bd4f5654a68644467be5292a691af505a89294146f24649b3c86b7e8e20b033e50d2a2bd979514bca2aab29242728637c97b3128e948a52f60b25afbec868af5e9ca4a5233b87ca425e96f23458af98c31ca4a30a1adb217ca4e7e48c64afe070715a3343e9e56e16a57429d24c53b27b2f0a0b353d4bd0a4c53d262cd4bd6e74d4ce63b51110a57d3b74a94c908174af6061119894b516535f2824368a9e881294bda4cbc468a1234bd4094a2847d112675bcfd465053d3a45f885668b72aa8590cfca0a8a9e91da4cbd26ef)
(k 9 16 0xa53e4819de50d0d7cad43a57ea187ca0b2f958a13a5df4115e455de18e6310a7314d9efb043a968211b0d3f66a3f446bee5240d0d76852ba4205f685829070c98abec2c5418aa33031f68189aa8294bbce6fd0b764c342d60e8686321ccf7dbe417f2ba084994340a15f7056688d48c49962a920a4696295162769fa86858ba4b737e0a2546fa35f2630379f5d23ece2bd57d1421e630f9929be76b1d03a190d0bf7ca1b234fc3257f0383892bf476c34294ed4287921acd5b8bd24a90a95d273192484fda0837b24a592925435db0377cec495f2819253e50dad8769be92be4102df9fc143f9255fc0e8624d4316e6fc3424d0a1274174c142fd2656c0e562949309374cac1469195f4174af458c7691a494ed319275b9c8a31bf05a8c34a0b94508ed64867bb4e22fd056fbe49c90a15ebd116a5748e9214a35396a192631d2936fc8428cfe24d7f03838a143452ba4508b7121a2a728586855ce69ca1aed74a4c5053d1115ad550a56c0caaa7a3a69242e4a33cbd86a8ddf1d043a9c3f97e43ad44ae5eed0e6df0a7519be1be2f54f5b97c340c7436fc3df23e4a0cac22ca79a8bf729f3231630d7e8bd16a95cfc7697b2f0b1a08b1928b15aafe0617a5bad45e96f411d2ed1fa868529da8514ae90f2324f966adce7530e6129589d3539290d7683aadc2a4a2855aa4c16ab1294bd748a532474af50b030ed0eab55b87521a7d0fab55894a469030e30d42d7aa37794122a5aa1b354a454ddea1c44868499dc634384a992ef2a4f9948f90e6499dc3e926951faa96790d5ecbc39946162a9394ef49935126518ef39a5439946f988d7df731))
(br 119
(br 87
(k 8 11 0x2c4a50ea8d259fc4854a424ed46864afce9489ec4d4ed2c4c9295162948924466a428d3dccc28457e42a7468b13a5224351117a56bb52a630a1528bd0f650b249e99a28288ade4248490d051174a95122aa84a763b517a2c84cd2fd1a3a488a34bd121445d2a54a9cca0a2e1c47d9db351725692a255213ed043a56290ca43f50d3e4e256c5e8a22256afccd20e86c8486ba63a15556afca0b34a0ba452c8488a4238a561293)
(br 102
(k 8 12 0x83a34b13254245d3b26aa0a77030a1429d25b87c9fb571fb5f999cd4a8b0f94487cdad352dd1a08a14329a068590cec216427352824cec4a9ccb764a9c3b87716a84a2e67b18b0cfc7dd7c3a9354759e2b653571559f8a0bf4fbaf8cfabddc7e9f23e56a18c5697275a0d8cbe12a3ba94e69314e474de102679bc7ca12a099ec619e8e89594a04448cf488934abe47e9f2849f68d09ad8d1d9092aa5398425f29ab3d294764ea3)
(k 9 15 0x12a74af4468c14ab242dd1a4456a262a0d8d7aa323a94a829d941449493b490ca5413ba842f51217e8d11116f4144ad4bd51848556850895b890add02b5112bd3254e1da88aac4c53d76af4c94a8aaa925550794a04aaa9241e528d1564bd262bf454bcab5bbe44ee0eed32542731425395a2a424e86ad5f83e50d37d8c10af95497a7351876944509d4cf0ed85aadd212af917aad192a115ab11621c57eab05ed06924963aa39385263a24df21dddaa11455251a444ed558f949ab4bd09553b2612911f22132f09584cf41fec6e9a0893d053d8895f27b634ee4212a749fc29e77332929888d9e9114a8ad588914c53b74c0c4a96217c33d8dd2930951f47f1bc7c9dec63ec9593a8eca0e945926a15a9414bc50686a4c853d282e9099d8e825263a9288ea8288d8e7b09090a826b818a19d2a729cec3f8e94f606283494754727448a2c251113152612226224c5fb2f2225383f56f41445133d0457ea545053d8494927b438e90914184a62f94452aa311d48942888fd19e55a0511228a1c74489433b12b3185ba47c883d8c44a0f5720f5f8e955155a0a5f632aa47e8b5f8485051253a1467a1287ba6772139a9446835a34b150867c0c749cd4a58c9a9da90cec1ce2e1cd219da954e14e7b2823ee6a889da632227d96a0f73b539db0313529511909115f876a45d273558296121dc890eeab8e89ad251d939d5460eee91093b5413f8ee48484ba4cf6343c3ba84749465fa1e2423b546749dd42732c69097e295d2175620fd99cd5411f7293b68a28299c84bf26655d5f50ddae98e97d26b9)))
(br 125
(k 9 18 0x40aac82a42a50fe39a343990d3a494c8490c14be931053f606639ca14649cfe0e3955a8712a4589522ca62be8b1428d0c15e907468a14854a95398c11c4ad0f93895aa915a908f9389829549abc7495a1d288a5686444558ad43be51a549fa444a5162911213f94e8d0b12f952931ca2a4e556a1d73311562add25183bbf51a282fd5283795e53bf59205094f5f909468d3f60a234579c4c57c8ad1260ab9fabe8b24e6a7104d4ee9322d6252bf4378f939a347ea7a3f4ee163350719abe55a879883387321e2219df228d8f1f0953987e97d162b50ecf09a9f2889cd2a2229a9c4ad45abec6cd11151d56414f94989ea559221caf1072222560a2b5f33f439fe861219fd541ca1427d909f25d21cc621d46498e7451834915e37c8527aa3288ab25282a84ad0e6a33387312aaf49d444382b67e873f93d0c75095b296f8bd57d0d1a20aa12949521d490a182843d054a64b950d7ec245693d41495509920df3052a56a45621d47c9fb171bf055291748c73578448eea920639a941da9a9357ca44c6ad4390527a668af37e0b430b1414ff035591f21a295f211e067f0ae286926f06f7c891294ae2f4cd17a9121ca5a49dd4727)
(br 131
(k 9 14 0x284b120aa51da4a50553a348292945d053f9055f88bbb450c159e93117434e55894a828a9435da8712b828e95e9f207d6fc152625431a34b73b4549f290a4e5217a7b08b909f24a9cc95895909f293a080e2a92fc737ca2e462946312a3b51a3f54a730abbf4d72321a414f95fa4e2eaf06b4588b298a12548d11a4352a6531876ac438be51739843c5c76c0d721bef94fc458af37ce71707e9ad9f0352cec8690345d92143179490d45e0a2bca318a8b14a57c5cb514590a9df2cd050a42a74688bafc3a4a3869dc20a5f50b94a94985b8a146a9d9a116cf11a414e9499dc4997aad1266f81cd1a8b5f9d2a90a95fa8c519511473946a9d222845390b2dd43491f2286722a5d23a5bf71206415f3511d2518a32568ba170517ae93f895ba5bf4114e2d4a745c8b2e88b99f639c8b929ca1aaa7d0ee45a850a24c736f85e9167f29c49b7dd32152853af43daa4910c62a4e68d11a5b8c5284e952a468b121628c57c844c14a0ba5529357c749f83f9455ed051d9093b869ca2821269594bf62e4a53f146434998939fd5545a8a34518a5286424a59ab71464a99a5f849a5542fd1213f94e5f8ad29d0f437c93f19e0a335a357f3b50e0709)
(br 95
(k 8 13 0x95a1a122c9235525048bac52aaf26b31256928a0a462f270c54a8435173aa562231d1746992cd10d39593091522a5224a848aacaf99845a2e22d22ab0c540a9c256c157a129517293891172814294174aa4e642472ae4cd1824aabcb14984ed52911023a92549ae42448d63b35470507f1ed221bf0d0b14895b43cc443d0e46046d155e2aca76689584bf458b7ce61c4b112562a1aaf0cd21e62ad49884a4a548a74946392b0964a447e8e246b3546f913d19e55cc6c62448d10246992a314184aae4e2a4539d32510b0d15a424b54a94e22309468f954cc50e29c53aac49ae449956cd49e5609515a91259fc35833a04c993a8c4888153884a54961926d2a4868705cab496494b52f856b345acc44a95b0943a4e8703)
(k 9 14 0xdf14a1d2a90e6a58282835fb1a96071d0a1a2850d7c2154317b19331cd637e893074a4d6b6381ae4818fd484929c52643ce62d51733ec6cd0fe414e6819bf271724252a2127f2dd421cd4a0b78c9f4894945c99b3312a44c254643429464a8c8784b94528a384b1dfa0899296a99a94998955ab3428450cfe43a946696e52a8d1249443d555b097c9290cd9accc1536f9cca3938ab28d9b0508739a4e4cc51ad59af91421053e54252d4ce61ce66044a1c73a4c14c2be547093bc7c649beb18f945cbd19263579313e509262464fd8498c3e59a4fe12a3439350629cea62a472953455c99a1be4395339af45b90ee584c14988224e6b73f6121465b9dc5ba24ad66be63e12b2112abd0870e643a964221d9af915e3f87f37d3b2bcc64246faac6fa94e6214c128d0f050ad469093f9052f89517b05578f91055e8a32b5f30943cfc4389e9ccfe4158256c5c4389899a84a1e7f03a18951055c94a294c92dd9a5f1fa828df2f47eb24c6af242214b7668cd325fa829ce56a7)))))))
(br 92
(br 129
(br 131
(k 7 12 0x12121a4ce329092f4ec7ed664ab1232212a511752d164292d0420612538e935d4a628388da40d0cc55a9514e61a56462d3c26c99a7e9f7d94f5192c44a2a462d421dd23a56b3d8892b151a2c8e1a21ceb10e9da6e4aed25e9d95127a7910a60afc5ab36c61e4cd2b4445513c99a5fa144fa8c4f98a46b048a4454556451ce49799e2fccf27c8a1d5db5138842c249ca8275212cf45e431d)
(k 9 15 0x1de5a8ef7daac4ac816b87f7d93d77a945293150e12414877da6c2060a46436d0d0e2fcef55a9c1f4b53b9ae3b49ec25de2aca1a130528687539ec5f943529430936bc956284849b34bf25e31e87098e85fd0c98cbc3be87091264392253d6325768a52d49e8972143a91a67ae9143bd4a4beaa9e89329e4a590459e8f24bcaa668795acd45590e495626d88ab4538b1415f68b843c443352f88beea20bf35e33050cd545f711338a522eb12330572bf4928632ae2282810e6d92bb476927829274c52b50e221567192cfc8624525136b10813fa949291158e5e932a90d14e52c84a895186bb4136935aa6a3189f3a84bd374f3ec9ea6a26e4b4343c4495ac288c14f21f69ac8424c9ba78751dea57689f3ec44ce13f433bc4c5433aa7a2aca515fa1a7c408ea9b92c4491a4eed11192a4f0584ba4889da9a9422567717ead498a714e7d8e9a797c4d642ef08d95a4e3b6ae338369029123417d0293a1afd563bc50c8a4ad2524b432868d76afc21dda1ad022058aa71119088950e0afb4fb04204fea794e10f2f0879788791881939fc20b2753d129f7d9354751907521e7e7f6b81c64e752d4a793b2766718e867d13f6b86322276a3a75416869310d53e4a12740c960a081a1c14a7c461224e3064a8176aad7e2229cc74768d74093539562630c14264eab2324d64229f2f49e222129fc44baa43431cb398e9d5dea3))
(br 125
(k 9 16 0x3b41023ccd642e9049ca64394674a7e6a10f354a58e2c458ca5cafd152908b114aa0c85cb070ad30456c95da19a58cd446926438e558ca5fb171077298e778409fa97bbc97925518eae594c249a91a2bc94b956211a4ad3f4992142ca4ed839251353a9cab13b43a9360ea4f83ca5464ac8d0a326d0226d074ad1b296fc34908df28e5a214df28e7e3f4a7cb62e4fc25725839824cdbf4b0558eb2b6fac483a6aa303acae5ae924a5290726cea11faa9d499a87258493516b5114a102ab6297c1c4c12f9514cd0b2993675a7c853e2ac5597c4f9d426e5e4843a5214f9d686631d2a59213a686979cc90a7e9325e2ac921366b9fc673aa8dde09ab34854092d1d290d0cea46a6c10f4f6f8849d5d29f2421cd0ea50871d54aa363c4431e1227ec6257635091731cb1cae224ad0720f0d1fac70674fe0ea9049d060ee5428a1c9c4ae4ea931dd224e5165650cc528650ca683a36429f089a193e49b958220f3f27ea903f93685cfe428fb94c71334951f283274492183a7d4705)
(br 119
(k 8 12 0x25b1d4448ea521d68321093949298894e58c9ac4449ca62efd14112729568932341d546a5978ed24228c7340a95d22c4205398bcd4519622c4c14251b297e890ac48ca434122e8cbb40e68d15e931c68b2983ccc84884aac9aa7ced6082d57f2d16b2103ad0e43098884f92e3992945d2721088a7ca53b6860eb4349cb476cce0e47529097a19272111190a3b0919e4a52733749214cc4d64227e3a531dc9b2227688ed0e12ab0e5a0a1299ca5470b)
(k 9 15 0x43d2d09f74cac74b5c37ca38698e5483aa8cc13a53ebf1ca21a81396520eb1f45e221d23a57ec71be74c35db0921a47cc799933485639593329c45dd70d31d0a35d0b125446671f5184ce86bf286a71172870b5f846947338f9171272aa17333b476a3453b16569f2866b88ba4e568fb95820a58faa42a66631c4da7ca987cac4253e2833f54c2dd305053a7e3e142588814fc15ca41472afcd70c639a5e44428507052c4ce6fc7e2e2bc53a7c51906425365fb1c26ca7408872fd1a495630d14a58b94418b15f88d2954f17918c739472c243a66adf13e37e1a72d3c4f98e8b8b186afc45ca9869cad710e2a4773984fafd4624a235bf0d25b17395071f858df1be2c61e1beab85840d262f3510f4986b2fc2862ecd46822f35b1a0426d02e558ca44f8ab27d4e31c9f6f93543c0ee53d8e6acd8bc4492833a7ce599849d150b26a149509dc8fa0e8b638bc1656fd12e1be835290542484bf54248c733054e4fc1473f49bac3b51a494ed589173b4b549cac5091a1d54558c8c246a72fd0a2160a0ed918df95a6d9e1c56224b214b53f28a8b96a76cac51e1e9fbad264fc9fbac3f50b92ac54681868a29fb23232465da889fa55d5928ac182ccc495fa1f4e98e8a1bae223b5331453f62e76d8d0b82cac296823153d49622314758e91729c758c5accce0b2123a2d45aa2eeb888a2cac95a4685c95da4860b0d4f8315fa4851b294748e88eba642a508121c40a4d6a3a54aed1294adda8b84fd142be8a911179ca86664652b45c4f8ce57cce821268519c99abe43055488ca427ea947eac49593f27e165388550c85a56938b853a94579195fa4c53941484fa9f99c15cb07))))
(br 99
(br 77
(k 8 14 0x9aa227ecc4cd2528aa1e88bbc2dc5ba2c33e9f1d808648a3529f413e67d3cbfab96e8b7e90d768464fd5189f5bd3c569d2404e99f8ad17ae987d0e13231fa6f8ed20b2510f6697efd13b4ab7e5619ab728c51a1b117788eb7c2b57b09066946a592852cc5be48d254a612fd1316f8b723adf90a124ec9521e1eeda1c2c528ef53d7a15a51a94f214a64a0a671255eba477a8cfa4c45f9dea33a44be3a2872f98ab5da2fc294bd97bbca18bd21e5ead1235eba613030df3a42554b11959211cc6f843b7d119fa8e16484e928e462348294f4fe22a5111a1b3d9a1473f28651c8e12fb)
(k 9 15 0x156414bf3bc2bec92f50592bed461f6bd1df1124af91f6ed569111f7053b5d220ca3454918bf3ed461d2fb415062235523e7dcd6c640486bec585f705a8954868fb928bf21afb9a8b0bee0a796f8c5082cccedb1ba47ca0a64a1642dde3a481b257ea32064045fc0ec628c55afe16ad10620d5651855be55a1570195846aa4ad152ab5fb7e3a91222a18a35f87d8dfa1832ced7ea3488df1f62fc7548a8d2a112fb1129f2dc4aba48f9de469254888d3bc7db7c8f9dee94aa8d7a1fa74a0c6f9fa749dc4a541415fa4a47ca445154394a827324f056f9d2fb2061f29492275929fa1f56e74bbd42216ef05d889f276aac2fe2a8d095a1a5e6faf420e4628703123235f894a82a197442e7ea1c446f94551a87237da1d5b091be2dd1137e0225ead818df4bdfa16f2782851c2c6fa027e91d84c8c5e956156a38091137e0b3322e829fa1465ba24ad24e5bc0492a2305999ae3e3f424a895b848a8d5b090899090956884a8e4a12b312870988c2c568a3929fa1e456bb622112a325ea1ab613037784492a82bf450d114a90ead1052987ea1288a5449d4384c850539b7c8891f56921495231de7ec7e1242c92c250593a8df6a51067495a3e81cd4ab78290321e9321e837e850a8c4254656be4a2ac6a8850a0e12fd8f825622fd3a426a42622957e9d2ab064bf6463f61642606a32067cab57e212e92124260685a8c5bab47c9252dc50ab612465097ea95de254a5038cd495c452a23f0516333a0a8d2be22e2ec950839a069199d4afd025626653a7b1495d0d2b1155ba44d54f55943439f242491bf47e8ff1152ab4106871d27ed3cde11256a1c7ca0a2554f2b66a53e22ab8f8a577a8df6cd))
(br 134
(br 81
(k 9 15 0x6f992bf93a443b97e2d525839292c5decd0ee37e7e2f48896b3f77a6c4892d14efd0ed90c75364b4fd3e59a494a711d80ad4ed6b8205f276ad41fe0e4d86f9cc9b5b99ea10f94ed7e2053f4d87326d4217e318ee651d52217e53d0c9b4ab243ba0e41d064648c9cc37d3fa1a1d4e4bd3f4daf6132324e1933b24abd4d864c94a716288ad59a2d5ae2b34f49c8714e4456acd10e3796a92a6c5ab5c5389b76d44aa24e911928ea6c3be4a2c56ad73c8589928ea6c58b5dca0cf83a8440ad44ee0e4d96aed1434389177921244878393f1225850240491accbd36bd24a4ee0e26cbfa1b26130312f4fd92121979299f9dc9798d624bd7a08764851e4a9b5ecbc0ea9b21d925ec8c2f5be1cc871929b978a1b7c439373f83ca6121632d53cef2132f1362c50f3f668446464a60f3f09fa1d1a4fd2d395632f6b8fd494648ab2c5ae2c59a650ee20d0e4d55682a444bcee0913bb7d06bd93bec9393e125438872f646a724681b5c82a6a949354a4bd9289129e22fb9f84dd0c2c2bd9f9052f64efb6f92311b274944a96b115f89ab7d112f4495435ec263e0df8ea5b43090c14bdaccfc3b4b13a9214960a2126fc85255ed1c37e860a7508b75aa04284aa4296aa91269510e3f8923aa4a5baf67f29125252ed438bd1744249e818f97e424b54fcee0eeb)
(br 111
(k 8 11 0x3243a8754bd92fb1924548776c2c438e941506508fb4f8fb20cbf55c9c8297e4f94e5581e686515059fc2d371d08d5f8bd4760e484a7192bf08d2f68b079193510e4697b2f0cf468715ec8cac91a648835e9234fc9df6af0a7488a74a89f0e98c8af1ce86a75e8a741d420ee7523493be426e52979225092f49d2ac92529789f2bc8393af5f7090ac9239fa354e5784f82acd52a8112aed5a890a0483bb441e7e4fd439290794a4f055089fca45fcd42fe528d04aaad7e4a60eed26a2fcfb127079f849c1e7215640a0c90a1e9398e8705548ab15657a447da7c11d90a268648646a70bac8df64d65683a557aeb)
(br 91
(k 7 12 0x58a0b0f0bd2c5293e69e242bd2c4a192abc2c61e2a43eac526d708b588f95ab34b78e91fab1a793b7788b2d67e106a90b177a6c58a4dae0794d89fa6c933e8ef45ac477ad59b0b0936b8939590f17a82a9e864ac94a0b3f1295aa1226c8d76d0e0eeb1161d67741d3e2bc1927383c254217a7335c94a225ebaccd53888a241e51ac924a84a847cad43a8fa1153ad3d165aac44265e74af53723)
(k 9 16 0x14e7dcfd56910959f6d7335564850353b1435ccd3ae7e42d2b10b3beaf034589323a9f3cad4578911ae8b206a762895206a7668cd35c8f97eeb5a9ec3ae222f511448cd315023b5091cd222349157846b142768d57a1266b24759093ae42bd5392319b432230b3156a4e4af16a4addaeb54891abc64b34a192f4eddf0927623652829294950b76bad422448710e27eeb2870990af475a124898a2051166a7c474bd908cd3ae2250d0b3bc66a3ac540ad46b936438f94748b9f7051619faa2ed48845c7642a90eb768fb1ce0a26c41502cd67890c249490990bad1aa142850cbc2d4f29b0ed5a93b276ef0fe4fd0d4309048d5943af48e9f276a4d52d70ed5491a5e84392aed2f53eeb0ea315f225448e2e515f6c54687dd0d235e9093ed92af0f94a94228592cd125ac8fa48e8a1153b43cc953615e9fbeced4ad641fcaf4d903499f5ae4444fe52fb28a49c5ced7582296aa112b7d96aa193b818fb22e469b66ac4e3071020bf55b5e222bdf221c8d15e48a62f954825613290af2aaa2c252af95095110242d43291162052b1111748d2a22d22f9668bf0fb9797eaf12250c2415542cd64895923aba2c9691672c94459cafb29e5160e51494a227d959f6af0fb3bc57cac91c1d16cd58bf47e8d741d164164a5a8d7768ed1622d6427eb5c495425ab346b85fbb50727858ed084a6ddaa11098ea2249c2d6870976a7c4f82163309538a7c0507287094daf441daeb1918b109b116a90f6a75e83ecfd62d70b529e4967eab88b341f49b5084f919539f4d725e9b5ec2606e9))))
(br 85
(br 129
(k 8 12 0xee7e87774a944588b1ec7494f9299ceecd14a6683363262c44c1232e9a78425d2245829f11943906334f74f12526b1943cfe86a70c51c64a33656938a533410f3f66c452109f15a7f92c268615a7e9d2a52be4467eeb15ab799e0e243c4488ba67ea7b34ce4fc26a879fc95212132751bec3056224b09519d23f5114849fa4ea324a8c89dc2642e952bbc60a863f44ac442228b569831d24a445d208192b0687094891912798c4462c9447453a6b19608a78884891240b04ad92d0dd64947c9319abf422c910ea959894f6289529d09a1c441169188ba59abf)
(br 125
(k 8 13 0x1532c72b49ca9a4e1d288d8e567312a6299a25475ac47cb355a3ac8b90593abd821af1747c3362e8fd8d331de1c55e4fc9dfa47dd25313f498254cd95bf4e90cd256a52562214a66cadfa4add283b184aa431115ee99999c9f8a12255e1de253214158256c9e1249460c8466cfe1612157b0435ccd9aa523be4efd8b8ef27f211f24853f3313f6b89566cac90c5e23430a53368e12974a22879f838c449f998f927c4a612ef939253e5050b1a66813990e88c241fc879f9253e4ee77a947cb3488bae3ea31523a4acc86168885092a5ec555e504f942c4feb21433557c549f93d4a9424fd130593847e6b15242183214fe4f05445d642c41c9c4fc5e94b4f85844af4a593c8450c81106a593be612df)
(k 9 15 0x60a7c7e8af6f86f87360c148499afda1afca18f9406223353d33ca1afdfad706fcd44f8bebd4882dd7ae96b84ab7c9aba54a8886fa95110a95299a2a5af357e86129cc137c8b8ee1dcc253893a0dbea513ecd18250c677e8c12de423a4b75ec260a13e5329cdf095568677e9055b8775186729dbea51fa50d5a5196ecd16e7e8a0984a788b5c1aea32de4a49452cf62214a255ae8914e284ee7327dfb097cc7c929be6b8df17ed780a2e17ac14444753554b7c88a2e37c539064495b435ec263eeb0e5a18a56f893a66d719a0e2d75696e49dbf53888e937c6fabc23e95a196e25622255be74a96024a474c6511222539bf1f077a5441942b11bebf57847cce9537d4a15e5319d9a50c676bc5dfa17ed70d733bf457b045299a3062e53c7e0b2b1be1fccf222909d2df121889fa4fdd277528fd668fd3a466a12b711184a4aa31433f62e1fa74a22950b782953929d2bd8489aa0a8888ba566752a54758fd52aa44260abd6fa0e3e1166f854b7e4e50e129112b45dfacd08faa5be27ea927e86eb5f8889d245dfa3f52d1174a97b09a1c7c394a1c5dfacf222748a97e8a9a1afdae3a413188a4aa3969254444ed16e990a949694750c459cab7908aba2d2174b5c4fd1f8884acc441ced3f748a32fc8eba44b8fea51d24bb5c225464a888c851d495d273a1c25df0b)))
(br 148
(br 57
(k 9 15 0x1827d1075f9c43f47ca666bc1d7eb120a1066288d3e8b724ce2af09338b5ceb838c51f44393146b5dfaa9095b7d7a484ef37d6ea71621631f1aefb72872bac7da0ed754909212a712f25e6fa148d84bed7a41cfb42ddea31de3f4fb728fb37d8a1ca7cadd6a103050ef8592f7da8c87ba57a24cfd10740a8d520e91f69efd1bf0f1fb0b1d2519befb0e21c64248df30758a6c8484092664c25f61f677a8e2223f0520a978eb22b3188bec0e25395efb90a2e2bcbd325df096088fa57053edd235cef42c57cac57bec40952cf2127d86b8717db055e54a34859f64acfb57ac5fa4cc3048b9f27199a4c3051a58c8c3e64676cec4868645e164864622a7ed8e561461c552931828d1822da9338ac666d70b540992cd2661db5114ec195a2eeb19246a2e7c8c977c260e95105216e90c542e2b0711a21e936b95efd097bb505838d7192af7eaa6564143a4df8a8df828a1b04df84becac99a7595e24c8d848af5493348d1707908df162848956b833cad9afd16221257d147da6715468389fcdf49c1e2e0e241c8bbf6c6d720e6f9075babc7ea0e6f8fb49883a87235bc25f241cfb1024ac247da124ce0f2120e7488150e130b1fa50c99cbd0784b25dea1)
(br 64
(k 9 16 0x17aa324a83a8425ea37da6c41cf67489b5b8ef51b3495a3e28e0e37c83a4a88a8df6eb17a285de04967ea37dc253650d2b13f5ec1c92a22609befb7583f50799a4a304a37dd6492c74859117da0e146e57e9f450c25ae1fa92a12ef66d940bd74c2d360ef2c2bd3ea8c2f5f69b24277936a1848609d29711558a427e8fd305f6830a9285163a52e3f4c1162b741ccc1c4b73f477ba542548fb3bd629320e3bdf6a36b87c9fab11d21178599dfaa11091d284c2ddea366d3c3bc77af4871de21df6a71dea1848fd41ca3099c1d0977a859a0c17da5c839f6931823bcb73a57aa720e7eaa45493362a86859254256e1170b74847cbf637ea843f60e1fc729533f0a184bbdf6a36b905072a8ca18fc246092f47d466fbec45546216a32a67e2127dd8c424df31d0cb6ac33390853a5476a84a914254a4e564cc50a4e2f0775974849f210e47dd66ba8cdf7d83f92f3f1d66b99b330eb2a67e35e427ca8c0bea1315d69383ad428683af4fa3f4875392141d424246f8a1c251151bedd60f98397ea31fa83a859a1d283a5443d214260e74a84889f28390749612a36b8fd3a47d9fa49612a3212b70cd51642878f984c1d3723)
(br 50
(k 9 15 0x21526ad2a46f93642d463f52a3e48b9f626e1285af55a3e4fd548b52b47eaa4a3311de415397d854c156e105424fb53af4a96f826d0abd14642a549196e49ad42dc759ae9320aa60e254bd74c84425464d90742d6a1de752f55a548669433f50784a4d2a2a428c9b5e96a8520a6690784d8441d7ae9908ed095569d426d5a39472c8dfa8d21610b3be4aa384af662610f93955a1f6a32a5d614348d2a1f6e55194343d0720f2b42c7c9ca4abed26ad083a2ef93ed26a96b8fd15a5e95248c934ac1c5488d2f52a2a49549bed5e2f4a92d4878fd859093f64731084c8d5a5496ad710b5eba4749be9187ecc6161f2ad2d6123e449c860efb4d9c46b877a34839f6bd5794e3ac9190553b5c425ae7d8999f70520ea1c257aaf4a8728fb4abac3bd1ad751b044959a286931828310649ccdae37c6bc5df2304e925674ccd2537e0a414e91464cdf2cd25690a2e495f2d70935492a8bbae0e454af095609be1270583bac20d2f25d823048a9c60e3e4e524aef51b5df6b1)
(k 9 13 0x19a4bd4324dae334d75b9bf2b12699a461cad7a19bf1724675a4a1f272c8d17a185092ac10499c686ad77c241624a8bf46abc2855ecd778930e28d6b88791912717a2abc5896e49992cd0a92852643d3346b5e563e484afc14e8d2555f2b1097284aa974f2630f95a6e46fd0bf2569b0955694254b5dfa50c3a4a156b3428699a4d5ad719a8893f74a6ddf0b045ba6162d490a847cc8e121470b0b17cc8c2dd5a5891a3252a23543336689fa4d0b15323095419214587ea12b6a9e9549ccdae3b52145ca189fd0d46bd0a1bb67ea975c1c8a85092b3354d2322e9357849ac4a108d50bf42354222283a5562c10bd2c52a4586346891cfd0e1cab121638a548749ab472a8dae1464fcbe2c4fe57c4437e2abd395d62d44bd824f62211a4f2867f83a54609422349356bbc6f96a284929c55af916a027d0d2f38a355ae51431855a2558221c9b51af612fb))))
(br 162
(br 57
(k 9 16 0x37c414fd5fd0c287177e943286fd84bbc468e9528c13a57a26a8d1be74a960245c66cd5fa254a522f431be7ea8719152588fd4fafe0b1f0c137c5297b098fbaca7a3e394bd45e861bf4345df20a584b94f923e162bfa1c5dfb2326608d2963f3b11a6484aa95bf178088aa3f3b0b117e8d578672bd9a58c336c66737d4b177e857853d0ca160c5c608a5465fa74c7e0b2b0bda785ea95be37d2520afd24a7489514abd6f86fcd5057ea0e3e24acf1216fa4a9f1bf2b17b4f4d85097a51c944ab04509364f9091454a242a56784dc257ae977c2c2bccd4690b16333c5d4a48d274bc2855e66c5d92095a054a42c8ba3f635099e0a324ed08d57c5c4bd4e2555ebd11a53893d0d3e12b4aa355f056087692152a1c42d0926b2152b3c93c1482891a6e12bd74884d7c2963e53a1c8a9231df2f84af497a4e8fc154649d2b0af468af25f096490b217095292713f4382c84294a148e12f92422be2a4bd1f49e0a14a53d434ac2e12bd6fbec37e3a292409531d11db1d044088aac4a54ab7ced9d876a82266af5492b6342e0a212a5091a168752d042048d3192367c74152fb979413ee57059093342c529da8ecedde0fb48d0b908eb12b3b21e82a51fab125613f432866308d4fcedd71d1639d893296564ad4e3051f7d85054b1999c15ca05793e50eb2a14689f28543409271d01fcdf2beb2a146933142254a1a18952a6665d4f8cd408a9285270505fa7d825490950bb491a0a7699a75ac4a088741501504b141942484778fea721642e42a142843a0490a84829417ea55bea58b849cbd2545c82a2f2b19e284678952853e8515edf12a509c62f3317e6fade2fc46b7e761fa6b0a74fd0cfb10a38b150e2864f542fd8bc8df307)
(k 9 16 0x3ec2f5470b1d30326c5ec74146ef6094267a2e2547d29c7d9d29b5ec247da06839f241d03475d2cd162518c12c5062a4a35f8bf2a4a78e88320677afc8299e9d8b75e9f48fa1c5e89da2ec9489033f50ea722e779173bcaaa1849073f4a310b40dd245dfa4160ea1668fb17b252dc848a77db04285018f8a92f5f695b7c40d17508469271d143055489da2f155886296e9724a90a8d7b07759747da0e19b0b41d9e09b9fa0f210c190cad1f49e0a1fa6fa95091facd8b8bf2c47e9bf1733d051fa8384ab062e37cfd41e0a910df22e67bf52a41cfd589072568fa0efd82a94839facd998cf17e3349b959f61216f9f63ebae0f05212669d71749884c7c9dc1cfb2123e99a41dd6bf518528ef66936fd1de95925668bf9392584ba421e828e9254ce2e4647cc94518a338c76770781a7c21303779018f9097d87797f0342e4a1d7014250b5b8f911f4add7013edbe16e43c2481946a51217cb341e5098aa4a18a38c0c29e765ea8c8ba4e3aeb83ad47485fa56e9819f21365fc949298245dbf1f119538a35f9374317ae9848cd1174199a84c7c6fa12a725622e9e84a6dfa494c122adf2068aba440d1766bf43a443a8c7ea9cca42cfd3b89f9255ea8ce94dc25f647c8c9facf37c9d81fd36e95ec748e9332d4fb45df2cd0cf45d425e9221dc5ea2ea71be83528b52f43f506a5438cf284678febd4dc260f23))
(k 9 16 0x81c9447e02b720a2160224292c2d36df12185921878a73be06e92328b90f37e562a272a0e3e2dddefd182749be304df418c13a4494eea3152414eedf8f814c8358b044fba481a8dde20ac1152df12581a027c8c182a8d7e2dc909d2df1d25b8793a5be770f992a227492d395fb1f146ef52c9c8296e41482cac8ba0b1f136fb8891120c9b0a52849b3f93f2b3bc14cfefb1258f9f7512567da2dfa207211153f5218592181cd45f9f71174b345b9be3060a0fb1120682c9495b7d361be60c3c60cac4ad356fc04304a392c0d4e0a392c0c889bf011466f829ecf194ac4fd0cc560c157e1e53f14ec112b88a2adf7dbac82852c65058182f643015b80bfa1ac49aa8e07190914192a485195390351c15820a59accc77c952126a29460917358c860946b12944daf64b0324247d219ac0495a4e24f190bb2581c15d20a64da9440d6252ba4418fa45cfb4a94ec126648d2727b3320b2581a8c3e6beb78889aaa4a511195a16b71118fa06a37eb5c50946464894f8a0dd450905490e6414bd299470b0e93f4a63f53e5b8f92f547333b8f907374af439a843a4fd519be5ba950607714d2a9f1d220dbea51416f90574a85f63f4c104194d4ae917a20c7399852a0e76b714155525939332232549e064652d49616a37785b90574a8419ef91418fa3292bbe6633e4644467c9606a36b8ef064bbe5e25441632870ff21a1b0427a555e92f77ba450d7a50c9fc660646482a228d8f9dea324a46882c8525a1b7c3bcf93aebe23ea5326764bd2548ceb5eadd4e444df21681ba41befb3be172d064cfd46878245933b4143bd46bd85c9441452c447c97b257d82f64aa33a6072f28643d3f7490e678b724ae95ec8d3709))))))))
(br 117
(br 95
(br 129
(br 136
(k 8 15 0x7f1ca6895d4656a342d4d699a7c20c9b1aea18df2b89d50cfea3116ad46850d46459ac83971a1ccd3e27c9b25e99a6a8f0b9959af3d22d6263136568ed37d4613345a759213a831be9b2568b5884fd434aebe6b20e95863a1ccd0b4f9d42867f5194e27ea1a566b29ca1ccd3e3952b58c1435a1635c86a62e558883cfd435388f1fe8b56a1c495ae4bd334c54347868d542a33f50cfe8590268c953a14385cc5fe125a891d85cfcb7a163caa24ed0e1a9911e394591228f419411cb31939552324d6e7311bf0d9f87f49c2149122d1f338984aab43464b550c17694e4c89968c742149199842cccb64eb9686ab)
(k 9 16 0x648a79ac643b499424a37f8ed55c74505318a8b58e95a3b51d1da4ee12c922a90a3a39501474fe45521475012133735af42b88ab2501474d69951cbc848a3264ab8e91d1169994f35141424d62ae661acc553c16322c4898d6a3979090a728cab27ddb2119215640a9e6a1ca40a9e0b1914e51844902468ea42bb423cead1264a755c7686c123a2b4c176842d469d10b51ae4a9a7e959ae3b453a0686c1828c523c3066b0515a3452214ec140c744e82a90b1d6094342c8ecd55aed5580914e891409ae76a3648ab1221f42ba46aa1cc812459250d35728408fb4510b48c363aa35e86ba8c82cdd2f156a993726f0d51a6c84992769093890543464c24ff430d623aab3fc9c4754e55b142ac42592a39bc2d33250a93162a92835b263212151af492b2492a2aed9783fc543250b211db2522a2452564c66821a2768ed31a768d146bd06b29c7f3150299121468a35e8a79d8d12569dd45330d8ec1c4ae32554c5436024252176841aa4ad4363a4760a247094150d28315143408a8cac9fcc61b1d4c848e32ad1458acad6209faa61a2a572830e629d02106a986a2c9190d4895a135a19319fc363aa35e937484a0a0a50e6b191353b6ab250c1999551063a90b314367e4d4689525d152ed18292a0485c36871d5589b212a32328a89524a9baf5467322a8c89b22d521099b9ac92945496128cd0d468112384909928a0d1428e87358ca7592df))
(br 81
(br 94
(k 8 13 0x12513150c5cc95db0b1318ea2aff13f94842d063a0b54086b1f5a3491023e91b2cea9a06be15ca9a0617418a87291c9f90c1c4de3a4a5212924894172cdd13494fa264731418dc4c90c1c4290b48c96aa46c9fc741c523251ca4fc86870525e83872a04919b92144c72cdd253e897a3a90c1c5464685c96ce57c399bf511922348572adc6fa4b0b988df28a8da5e37ea28d24a17375515256fc2e3e324ad10ae51ca4dcff8e8c931d9c9290a47ce69f0fa40aba494c2475230e535adc8ec950a42c92c8c836fcfe870925a90a3e1ac6896a39a133716a84bfe5f0113e4263a1a284a444c50a4cc763647c68c7468cb468ca427ec24250b21839214c4a1a7e1d491a168b21767a3a0c4c50a4cc7498a6a916f87d26c9f2627510a3e8eb551a240c745586f4da464b0d)
(k 9 16 0x4644650b415db4310b5ac4485a0b25119474ed7f845c6dee27655b7e024060a232ed2523244abb633070813186bc753255c049b91baa838d4687059faa435ccd4e8ed5486b99a9d1daa91da9555880a5480aa51a13a42c24b3c2cf7065469011ccf742aa437d02378ed20e6fa2309318df3aa55921db0520a42c251121682c94a0a0b074fc845a8b794885b7c9f0ea80ade0a2a43a9aeb72429f7684763e51d3f58441d0e16df1da9f1ae29cdf828b58eadc2e4ea4f92224f054d5ae8ec95021be42a049111d40491539da2431d404916faa51a1449fa8e459d46b93a404d75aa043b4df5c92a4eaac8d24a2e5da5aa7e224a41ad3e4a5af610b51d63a18c416b9375113e46e3a6bcc466a621363ed1d0650d3f8e8a198c6b1f53e4b5272bb3f6bc444c6230110554a45330d26a20f5f88907769011124e9014ac444a972ed55883ca483bb43353f1120f1d15637c60c767701468f710b4b62211b27cfb0b8ac1c4fcfa1f53e48c3442a2a8fa1b014cb4443454c1cff8e8631fe7588a0a10988a4b132124d5054463254c6d56287093fc4098241d531d083a056a425074ec442363894341e42855c884a153a282851f553055b83fd058da0e88a9c444e656c24277078ea5222e22d14689d8eb071fe8b277251222768d8a89d9aca19fce64ec9b0fe732769142c2592e5))
(br 57
(k 9 16 0x82a7c20ae55887faa59209b5e993091ca95bfc72a56a18d714f2ba9c150b1b0548a2a14c58ccac16a53d0e3ae57f86b9434faf47f838a4a9d91b96122be92cac18dca1caf729ca90a772a76564947bcac93c853f438295327499aa6022472510226c9d29e5624b29414b17288496a769aca72764960af74fd0e1ab71a25e992122bd4360a27455c7d2b80b7c08d396869f8e88eb463213f1d3260229c950ed236869f08d8eb461213f210a74a9571194854f434fcac50e6616f4353b960ac11019191b1414352515731b9c9c2dd4f2ba9967162558ff2ad3f1f1fe82cae660a795a5495b442756e5894e3fd56e523e8291f1ca9accdfe9fa1c444a902318c919282b96a621a21292b2511415cab74e813e568b20ae5539151bf110415833337d2b2116f0d344869418a838cce0a52d434ce22e55893b0d1394c6414ed95d0ca0a528295135dda3b59353085a0858992e59d838b5cc99485bcac8aa32e582ccd5223a8892182a9c24b054754f3b1da689115a91d4854f43067a1c7c21475a0a2223ee59d92182ccd3f07)
(br 65
(k 9 14 0xff0a9858ed7fc642f5cb092028492744d2b8282ac42a7ddb0b0854f9a309256729274fc1686c110d55848583274f8b923d0d1ca86aac4761a997b91d264c92864da16bd8489389fa4f514cc3449d829f2f60b2512a1569f429a24fc94957437289fa4e9d28e8f8d193aae023942c49d7283968695a753f2782850d57210aba3842d0e7ed185899a4ed126627e86e5143998ad1f4d12664f2b7f85784ec9d0a05f16c634ec9d334710b4ccfc5791e27d0a4fd2d24e9d4cd0e1b11082cfe52929296884163333495ca27f2986a4213b0d3249912150e1a26d72bd21a7fa7d0a484d13952b11e7fa7ca384cac6770d8a89f484889330d14e4c9114fb459a4552915a5ea24515058ca3a22ce58a8b990a7c7693b478d14850a47545455330d54c1c2e44aaae424848ca3a90c1c8e8ab9ac05055489912948d1b0913a5591f01688ab253072268fa8650e4627ea1aae17090a940957055e89589991d1447c4c9570bb189991cfc2a57a4c8a92449d22d564c52d253072a31fb18bd26647470d15395e4e9294155242d564944897442556855e84e95281345314cd0e1adf)
(br 49
(k 8 14 0x76c34548ab688b5344c1728ed3463286bfc9984853ea97693227d830513e688e55690d033a6d0abd0854d93a215fee55bc2456952202d14ad3218480a128523a82a122a6bd34491aa602994dcbc5e9ca4754713f4386868c74993244d8206469b5baf61213a4cc344caf493a7e0b25246899138285491f55ccc4d55268a1b1380b7c4a89f6891f09d55c4dca23c689be9d0d189aac49d6a6fc36022ac9d2668693372c4e0a4ad27212434e53464f43045a7e562ac23e6aa1a7da227cab72ccdff11086abd324f92b3944a51d768d190d0c27caa57919415cb33549250ad92d1495c5435c841fe6e2a4812768f130c513b194289f394ad464c58a8ad669191ff154152954ccd162a51527e850c98abb44f9ca5ec94df202316569090972c4c429da184728bd90a16126fd0d3707)
(br 41
(k 8 13 0x549331313246d522f63f330d7404912561a32499549016886ba64b70d78da157a3fc92c1dca0e54750288c1c5497a48c2c5b888c0480c3533239fa6c395011a30b434f721ea6088ccdca86a144caa4eeab10526a5bbfc828e592bdeb620b1b24af720a92c2e6e2c4bd18a992dc4548aca5ae415caa983929505572a6f70e5abccc569322e90b5a9357ba1b370f794a0a908a941454af499328c52644860ea94091118af7558852dc88a4a9986d1e260bd266128099437e6e1eea93e98a813fc8896e19b0b245326fc36468b)
(k 9 14 0x2f49125484a0268a562bca986a649f02de4a426366f9ae6e2163956f092230116e6fc36e637d1195a2c4288b2f56e20284a1a6121b114ca6c4c93351c1331b3f84cc6cef53558991be4ca44c91bf0110ae51071beb1264fe7bcad364447b2dc54a131b256869094050d9bb7c9592b4868e3166e264a994c1c22ad14850da3c2c64894a15ca868b72b486a664af745c4c2dc9bc2e4a26295bfe224250513315132cd12b7f92b82aa636253193150b1054a632628d12f617152424a49988a0acd02e9c4479be0a94aa60e2ce62c1c5cc7c4c8e52e6ce2e53e6b1a2415ca5c885a1288a0ab920aff4fd0c83a228284698a54a66522344fc157246d117fcacf624a88c7c27ce50e23ab451e4951146d175b10523a88bfd3f435590d2b468846abe1a9911a4c99a4356ea9132649a25e911495ca10abd264325525c91137e1a7b95a6c4c91d4a4f71cb055489b2b494a0aa92a6ae98a6ba64ca162e5478cd0729be0ea9256df4e9574dc4451b4c96f4786a2e262f4ad1094057aa70df439014357aa9182869729f1525e90b202a9688a72bc9f2a61a991094364a4362221b2521b115b845613738d856c25be8b10d5e89f8889f0cd3aa2c0cf094050abd5b8a9236405febd20288b4492a364fe230d4ca6e4643)))))))
(br 91
(br 94
(k 8 15 0x435014149792384a1642484cbdfe12e42c6342d0e0a27e2430f404214c7051db0d958734fd0dee2bc4760286aceff20a4bd09919fe85cdd469b21e202f73fe662870924223aff7bc06463fc7f9218789b4fd0c1e5fe21aff20290c3dee3fc7fa1e43e434382cace64fc50e12e50a1cfe032323a4f5153946fc766eff51a9c26e422373d1ca92c844dcbe124844dcbe0209b3189929c9f39d0e0ad709f358579fe8b12e2bc974dd0ca62e49713335a2c2bc8525c4bd0cd69b3189ccfcaf202ff04b9fa4286a024943c9023ec85caa713e1413ec852572ae547070ee869be2431b5285c9ad2e2bd561f4649ad0d3141f48a9059ca255e2a73987b5c37cd66bab5165185192f2f12b308e2173073dcc9908ab43602af0929db210ef0d209292730d7bc3d3713)
(k 9 15 0x82a4c80a2282a744744ec460e43dee20e29d8345829cc4962224a88a4c498c12754e29dee29c7757e667382ae4648ed8c8632663a0f2630b531b34998884c9da23ac12754e999cc506229382bfc274a58990520ac1838df216c94d90720287a0ac15384dd136fc0429e369bc1424d3382852d04eb076290510ac119a9d19aa56b882cac82c1c334a7a19ae1d50583a04839056b90553a7441e220e6a735d2b2670782ae53f2123a23d4a15b078a89cc6445c1c29e0f210fa1f4ee1327324d4f2b8288087790c4c475daaa829a862b0723d9223a4ae2b072428ac05aea924a495da204ed29e0a25641e1e6ba0408b3a9c4a891e815a83a8895a883a567538d45314cc741d5325396ab114e6fa4a27f075ac446b8d79ba5641c2664e8db5d4610f27d3627d1e9921e4fb7c144b14fa9e862655f43c87a72df89c159a3350727e2154e50d075a951929be48ca2a726fc4d16264df133233bc7453866c752b43c89b5e4a1374344dbe264df3b93f4dd2b2731345c158b0d0a6828b1414c6266ff1630b414e614c58a0a7b98c9e95318cca4140ea829f682f78c9ce860f2ff3dc3fca31e612c920a426464161628cb1415ff374d82765211d49cbd32ff07350c147f8997ba0a9b9588ebfcf7202475fe4dc1cd0b430ff398ff49cae0ac1538a710b33050c15fe1f5022c505479729324229e3a2664a1f4b99ca8c1413aa84a78ea222171d4c89926e50e42a72df33829cc8a85ad0c3aa4c998eb143a831c84fa23c7d99828d433b92818d3635a74358851d43f9cd46a18492d4944750939cbc96a3a9292510b1d50a8d32c98390922228d21a08b131911173413a8a0a4aa39d911475330709bc7532538399075192b499f4a7233095cc15aee5))
(br 85
(br 96
(k 8 14 0x42c7fa0ae510b51b4428d05928a38e86fc14b18cc0c4050942ca36881476f40c1428e3aff728b122e928e58cc1607372863dd033fc58cc47b937829628f20a7f81b51248c14b126a72a3a8181d0e3240481c158aa70732324ca0c29e434303bad66aa34f88591b0926aa1c057a2867307784a02a368c7c51c68d0d0620b393b81fd063baf43bb463e39501101424f7308e545c8b34672835787bc753926623a9aa25392d5270323a5be2280888a731722c24e729982840ca48bc743096b357bb951f131ca1a272ca4ac8e5949db21121346aa9ec449091b4860a1732188d451a0e582c6d111051cad13fc4c5382260ae5222d13fc8686252a09fd011a245d0392a42ed11e22641b94ff0593846ca50122e81c158afb)
(k 9 15 0x86ac52523e40c92c2c85d0d1f479f6a32b44a5f628e1a2eb1f2951d80b7c4cca38fa264cc7144df61fe8fa3c71a191f93828d03a1a3e161f6952c5134dc4427ce57d89a94a88bedbe4e4273113fab6261d41d4fead07588b7d6242c84cdd132131f2127688fcd622fb5188f2c490a1a27e22fb12528e5276a230913f2be1a11f1b728a34fc15aeb91a28186891f9aa1afb0d18c91f3ee1aff2267dc16723ed030819f93f059284751f0d22e9a93586bec1ddf6539ae4351747c14465a2ff8d814f4368c6494a3b0d1194d82b453907639aa3b19a1c0c4d8a713e8f8cc14688d1206ad9aa1a4860afb6f88ba4f0d21b1321a43423e6aaeb463eff0d12d5259f91e274474fe41cfd4e4348f89c0c4e53d4686fd1d3f4d88f2bf332731f0d75187f1c55b3f2068fa363d8d11dd46106d16fd1e6a2549fc0c7f91e3fb4686fb88b346b9f635ca721a778f89b29cfe1cafb7f8951a28f91f92a0c8e868c7e723ec85a131f929dd461ff15089947358fc0498a266ba3e7dc6c44c53c7e0244c4fc7d1d84d0c8187f89884c7c8f93efb5191f7bc955a224ad4f492aa2a1c248fa0a7fa06a7038b4422e62ad9aa4e29d478692984854a24a782bedbebd09fc160651d1d47cd7869ca273050f78e9af0d23b0309ac4deee547872a3b131412832172bec72bfc35e2e434d74cc1636c5))
(br 87
(br 94
(k 9 13 0x1fead0c23fe72c10d73ed8222afb56c6c56899aa58b070fb91857091629ae26df101173054365620b1b48dae14df6105959292e642c510548636485724a490d1ced86d0e0e314a91ca99256244d6485356bc6c6fc342b52e41cdf48ae6267b094b262616b433887fcbd1b41c4250d416a61f4c7430e5379da0c26b64892bb61b13080b5cfb436a221a490c63399687234c9154248e9094a9ef431094552a3ed437bc8c2e4d62368b7dc4d5a9b11da1a0e4adbe28f212867128e1c686df868a91c4ad12ac1090cac46ce490d1e1adf328485524352d4a4714868707091a8f2186a12df5ca0c48d1b1fe84a1a80a354e0f4488634ad0c489014acd45ca0e2641491c346f91b8acd47b8ad53a35f64743aca5210a78ea434b1a2a092976ce48e88d1d642df838750ed838991f4712460a808991c476a4a9186ce4849f689901203133ee6a193531ec3a8fa63a19251db39869847fa1a3ed0d9ac5536a3)
(k 9 15 0xad23c589c411e933a83ac45629b1075895220a8bc4445dda8892182c1d3e41c31a2e484eb1107511983c95da1f7352d52507a4649e7588a4c1d51e4e4e5519beb168ae42560a2566b9d4b18c9094446bc644ac9f7dc851a4147fa0b351f61f6934a9173edca8d23a588ff1ca68a3e6a3da59191f61f7113b47d88346c15729f04457247a4cea1fdda4cb44264ca4d483c448384f8993511b198ba4d1e127055c895c451d7fb96724d42c51f0522295a864ae329aa548084dd1e758cb4494a3a4ae2226488a3a41a368625623e269311e8d9a8b911e8d8cb94c24d48d1192362282a5420d729f03ac65264cb45bec11f64651e304286266b88d0ea9b7da8c4da027db7e424951141c839f6df23288bfd3e3fc8abec1f72f5689ac4dbf01083528419948f8ac1d5208f60c4c4184a6271128d3611997a231347c244da56ff125849258abec4d84f18c8aa4b531414f63317478972a53a2672d4551d7fc1dcac920a8ba1a3964a22c45a94484f61fe7b72b2490a1a7291e434c90e52a62f1d1154a9173ed530538a4e0e24c4694b213ed0112646d3790c14415224851312641e8f0546c341760a20d015290164aa48094a2029382a55be0ff72c750520a4152a1f7291ff1d72a3582c5))
(br 107
(k 9 12 0x2648f88c0c4caa48191113247ac61ab513a4789d819035888f22aad54b244353223b0d5ab1482a1248531878fe41482c6c82a132f4c82bc3c6f16243506819fe0e424848ff1b56af45891b07b2150311206ad5c85291982c0d1b20245d0346c9582a658a4247dc841ce8705081a87053f839c163699212ad5e89520ae50959ce0ab112a9294382a02bd1024fe0a41563192068088ba4c479330382b1582a704da648ba3e2245c82a660e10747c444fe2283c356a13aad648414e35142c4860648507075e882a4b0721620b198184f216416336f8b90593a3c58a028492146440e32a782a75821db1722e85a4f0510399a4e5053d8b881d7c3ca4f053dc4440e32849032c4cd88ab48ca120eb218883ac949fa4ea1c6429e872b82b043b6322c61a4f4cd88830682e59094b17b213364a4e52182c1d729f09fa6b0d7d915435524f84fe230307d11e815893f0d5a9032c476a068088dc55f6a96481f684b252a2129d4fc841cd19a09f68091b05590bee0ae511940890a4a8ca753e4d5430818ccec8ccdc88a0b2747c0d824d5371cb2f15f899118184164294cfe0e7f20a8683891b41cfefb72ac4479053f91972952a521a849077690d4d46321a9a94750e427588919038c667f2541c435db2782a7d72a3)
(k 9 12 0x8e94a58a6c889294694a58ae407da073588a357211f43cd44f9a281c54287357f93581c6454a064653f0558b34445054a882a7e42689014166a25490a047f89dcd606b1207058cb0443a3a13f40c36524352110f0120640d171d12186ca51a26a8ec854a23b011061dd9a3363b0d4c939264294e64050f40c844a5324dd1b1233f49c348e937908938cc0e0ac513e4255a2a535314ad8192317223a9aa8f2b86c0cf62072b2122c896212d14fd0c4161ec539842572455ff3d20e13e46d0e1248c2e87942d0e1b2110799883c8525a1c1506bd13e86a2227ca58e8938874ee6a8ea0447e76a58084fc444c89b3ac342b6066890726b038c89f8890327e0ab16687da12a51f6435254860e9f5c87dcd52111542c634dc0c475fe9a89bbfc928778ca7606ad648689722e55a4a4b91a30d41905424ef130ad2ce9fa0c68945859de131f2864de064551d7f91d2b63ea704dec6a3d866a27e83828ad28ad1848d10d69f2465455b9aa44b096715da34786bec9c89fc365229c8390820e7f29117215490d4b4a98c91d67f2921a68c740cd06648b94f8eb21a1864ca464a8f2185c1d7aa3))))))
(br 85
(br 129
(br 95
(br 142
(k 9 15 0x10b3113271212910aa173214698a262ed22c8caaa9eb44e226229c890e28d39bfc395022eaed344ea1b51a424a742ae453ade204b63890585a4686c109b6891608aa086568912b9518712050a4c422e627156871344930d1858e262a043f8ce9b4c81b61620493344e2b96082a9362d6acd0e127796c23d3145850cbb5924da271182436a27794384c2d2325091a492ba888fa0951314ef9884cbbd131321cd4f431254f64e778c51fe26266576b40842d2b44d228b12260a9e6a0fe304e7432822e582569332b0a7429329b2ae506bf13499434aca1899346af317fc6c1c51642c73608651a27514e855c8ed10aa722d5a494214b6a71de38847d3e168b489273bc9b15166b141d4c5669227127ea78cda183ab349b689434fe1b0b4cc44204aaa8686a243a90a8f1524d5822051142a35720e2ad2344465650d0b98a6423c7f2e90d40aa59a075455252fcfc418e7331033b1359293f98dcc3a93141a76446674f2aaa2839a148aa36b221b579a90b0aa81454c788caca09654d662306b21749327695a4a81a892584d0d220966d2049a9da6882da1502b9222445a2990ca42aa536df)
(br 136
(k 8 15 0x4c98b371ff350ff9ba87330c54690a264eb3127a928a707566a2e6a4f44290b8acc453d9a538cd45cd6e2ad0851d64227f2511a4292a4952256cde127f93748410291a1c962646c84a37370854dcfe622869b895a0c2468ae485bfc4a8c2205329193d541fc8598824d3345c4c56835a05332748833b04a734448b7d721274ca7422650d4193a653a458fc68c6c42d166893126d1349d4f4c99c8a92a988a709d39ccc419170b11715a7b7d9a4f551132608aaa64a74ed0c506bf1b14f8595f53e66677fcac2664e1169189c042ca614288f2b64e2628715a1fd3345a46261339b93395d04274915388f45cd42154e688a724d3345cc5fe24a9d24a4692534ab612e5)
(k 9 18 0x1091d26fc652511949522b111b49e123944ad0a48963458c9fa12748b964b410b944c60c9dca3a54195c14829fa45dd22c47c97a891625ea464a485254adbe4250d26295c543a52272c94728c13a657052ed648aa12314849731910b4cca75ca1343829434347c93782d552b1f28488cc9d09a0b96364550d4650119b2b6f90d484cd2824660b09748668cd42dd34109db3513426866284fb346f8ce5cd3c4fa9f09858992744ca7c3fa1699a464f053e49d9f214f3b82885d55433a6820f782b3482a44e9172c1286629d26737eb32b1f2e592a048b91322649536454fd66a66820992b4fd98c6d210e53162684c95f229e84a27252828ca6653d092871392a447eb948dcae0a9309f6084dd4360a7c98ab50e4953645d2743449e8274c142169da82a3304ea9590b2f55b255cbb42b4e5929fa14efd12254ba448952df4d848c94a312524a8b48ab449922c1898c115a478c13f4e999836a44339832b2b4e59298456839a0582a71d22b41555aa39291744d2b0ea56c9582ed08dc35194895a21a8d23286a4656df5c92508192a8c4ad524a86d254a711542e6286a2d22fd0910cf2b3092b245162428c87195a2ca745d1ae924a1318b9318aa33634887490b38a3486a2a8195b7c29e36ad66cd4506128c90913598c5482a6b19609274544ae83197e84cd1476d449d853cd5053166e1ee6795c65d214f3517a7c93331127a0a6aad26a4d4b9a874198b94a0cae36ff)))
(br 102
(br 149
(k 9 13 0x14a0e2c5aca6445862a64ad2888b3ec6389f62a66b31108b9f87f27c8b28952fd0fb22e6a12a6113a9922e22e90997f863a0d9e28e888732229d41a653e15ad13ecfe3fcb1a7e4ec448e9638893a990fead53d0c5389d63886a22fb24a88a6cfe0c54cc94fd3a42649d5396a45c453e2a24e917116784594efd232e91414f453d44a21354eb1ca893aa7a1c45fe7b082a664a34435a6442d3268cc427d4f27aff4cb149f96353d9efb8888a8c588a648b27efb7e87dcd541081255324593f53df7117499ca39265385a9dca198aa77f87726ab18befb29d9f1b1f212a56c550d9a93523433a562251c214753dcc6154f73984891b594448135a7c57e6a88a1648519455114768e475ee672827c90d9a85528e6727622544a8b44f78e9fd3621b3527e565ee33c743f93e234cf111518e8a399d5126a9d88b1d06232ff2945d444495119aa3251119a09199a88d8ed0c8aa3a88d654edf)
(k 9 15 0x889d224dbf191d20ee398f69f0999fa0e22c527e4d519485d24453513b9ac6427c679dc8424d1198a1b1d6f89ad54529031d92a6c92a3a474df2d4ca4245ac445a9bf1d22236c955a4445ac74223278ec344455a16a718ec95a258d1b4242360a3a962d126a1d562df8c884a0a86b7c0ad58923356fc64748429d3476fc848893529505aac94222994f86747888b450927f253f85542452902650ea4c903410ce916fc75364849e8df3a64292885234b18ca7c8ca4a1b636910914791926c9f4289f4c88d2d5bf1d1358da224464a8ca3aad53d0c8c87f2368f1154454136b7d3637c8b464d11114551a7e88523e32a708f8d89988881929054951520a9ac644092a36c45be9b489350e635a331110b43232df0ee4443aac6328f1196f840c164a264368e635b7c4c99e229b4f84941d5a236c556252d0446d177e8df8a81167547ac6333506fcd636f9135496860ff4346d4e3448b4cc6d22a92a651f1156cdc505094783bbfc8696a7f106cf16a8f8893574909264b51515060a9ac9422e6ae9aa85aa3c3f899678a5264a8a051f251a25a917118e89aa32ff067418b5274be3b9353e45ac44e2cf1622d48b9ba3c45a121f3095a9ee7f56c4c20a7ed044dcd63626e2a137354c6224852713252c943a4fd37e2a93d1d063f410236a6d274d637050a4c6e0a3f66b0d07ed05358dc544da669889b9ac45254888a9fb411fa1be8b8acd4093a8c6e6af91433f6629287f2bea3b3cb1cfd4f9ac455afb))
(br 92
(k 9 14 0xed08f8ba3a464b8a828ec2686ad0a1c25de1da9b212ef3f89f9de50dfe85538751b4fb29d1f1b14e0b144dda7f5691d20cfb51876a44b129d1f251398ba3612f2b8683acc61219c539fc9f908959fc95a164ae91ca5396a4d48b96a53c75058d84951940c15fa1393fc4c4b851ddf2142a9c26c8f3a93eb588840c940fb4099e6b214144f89f5396b1174b1447626829627b889c748ca445291329cfb82a16364d51d1ee49626ed5683ee6ab11f7057e898bbc89848c4ddeed29e588718992b53e42fb0ef42a9c1d47b9091b89ad622cf09b338ea4b96a26f0520a3a92e5ac443966e5a884c1523254782c458d0d2f19122ed16a89c7452955154ea17509928a54b8899d56b115684451d0e592d7e2641490a63117d9fc8ca3a8893b8d82171d3950238d0e4a8f1ca8890946ce58ebbd46d112b3b9f621d4e14f4346c2254e5b1f69719c18a46c4642748833eca782d3cbe3448c8ed9a8b53b6567722241632464c58ea9dfe1065acac1ae6e3165622481a1a9c10325103218292188bed3e1fa44e333514e135519d56b1105aa8e8689c741028526e204e58c9d4c22154f0511a3a9354dcee23ab54083aa24daed1114391d3b54626e672360ad14784854f351217d96a68921538fb11eb5344eb1124e1d622ed77b0423e32444b14d90d2126890917aed56c951d0859e8811d563191359289f90941123358c9218ea9c58a3a9ba190946c56c942167a1d5627bc648c95a46522a726e6e2c488a42204912227f5890d2b31d465eea708d8891d5051119cc1909d2475ee839589ac94ac909a0a6b2115568c45f6df)
(br 96
(k 8 13 0x29c53a7c4449ed0d3eef0888ad76a3e6e27a4660a92a3e8623648686ed125568832b6ab1177882a223dd6f9a9da5aa3c445ca394d6ef89a1c92a225883b51f257b8fb1f64951968a3e0a222768a3c660a24a8cc16868f29c92a0afb2aa1d3378aa4aef8483a91982a3c8ca9e3a20c930ed113059388b9a9358ca3c4d62a4ec45cd6de23e8eef89a4482898ac5058a8918c91d20b19a193746d1d2864d55a8e90548c654e1271b4748e9a48c8c5465ee50e0aa79594124f0926a93a5698c4498c548a8e99ac65de233390ab3522331131aa8b522e6a4d62a829a4aa9198a9434660a3b66a9111238c7626ff)
(br 98
(k 8 12 0x2d43be3a991d2888e58da9c266627e9197482566227e7a991324750a27d554d53aa713e3b94eb5889a40fb2d4d629cb54ac44f6236f914f1d0fb3f8d64ac450a2d51e4943a8d229d03354149a9fe98c45d211388c6d2506b3a433a5623311110ce72c94d63fdef1d4ca6c29cfe275de7f8ef12a4ecff8299dfa0f744e4af927244d25a8c14a29133be371d4048993d4092b114c9191333107f3be6b211161167f899ff11145a7913445173fc05d24949929c3dcc297131475014caa44066ea793789a2d1ea5)
(br 94
(k 9 14 0x22c8eb4476916295a283109778428e55aa6c16b1d4091d68a94849130f789c65164748b425a29147c943f9f614b4110e95778ff0611c543359fd364fc8ebbc47686ff53919424262ed345363454b3914a26e92a7b094089b58b9452936414a33bda31d1053dd367d919458476869bc15a29147c6c294539a2ff8c89ba962e45cd122e26226ff8e909098a15da9b07ba15da911de344fea59289b29cef3ec98962295a24dcfb44d228f8d89b0fea5226912268b83fa964af907f89c043fda253c647fa26345471d11d4969623c929fe260c29b112a521e7b09a1ab48ca369292146dda31c973dc7f10656a02878992b14f19232810a78ccc420cff2113d8ba270152921224ad11e3f9de185214dd1c90c061246c41a1253c65fee902f92b3d3a5fe3fca5082c65fe09651a44a58e91d2948723a92a46134347909056d0e368aa3a1068b21632ff2954e425f6df)
(k 9 14 0x13626e267f286ff0755884c52788b950e21d4a8f11d77888b950e474fb1133f9dc8ebbc3be3a8f52a8c44cea25498a4e87348929a5f28eab43a901528f9445fe0ea9b8eb7c0d71b28dde7d8fb13251bbc7729c146d18e8753962244ca1c752780a3d4a2648f24aef1254651e56c4d62cf11b67888a0a993b5fe33cdf0fd829ee264ed7491944488ba5beff4184ca747499c7491d4d55a7f2362b6122b5a2286834c88ba12689ac4c9dd4acf1d2a19514c88cab5a2ff898125a1c45356791b93a447c91b495278283fcdd4388c2428448a247bab4fe2643fab4fd679bea57d8fd10ead3a414b2514ad1889254452176a744380d74344c74ad5284cc4ce948c6c10721a193220d4747546245d2283133a48ea4b4356c25de3dc26a8ec4e8644cf792ab43ec99a88ed3ecd12264aa64ce4e9314de13111de7fbf490a4a3ed0924a99898fb1fe88a64ed95ba4485133a4a924dde4ad4342495a86ed20ad17fc6c2434353d0e3ec0d69127e1337829211ff2b1da88cc52a4652149451e871b09ac650d445ff2b74b7d36c7)))))))
(br 137
(br 141
(br 119
(k 8 13 0xadaa7151ca9cca42a52776862a1d5315b5f8ad0442a731109cb44abbb6320d13ad0c9ea1447d5a72d2c1a36fa58c1346b739888265226bd041ac7fa5cd62a1da24c579ac7f57da343283578ebfc10e5c8b949b94a1b5e5217e56d5531045a15af3d888a5a2a93ab45eb5e83090b7282990fe49a16564a42d683251125acd55a16a68d0d458e95b2f4d126b27048ab6ab1f9cbe447ced9d89135e6a4b5314d48fce62213154d5e3b0d)
(k 9 15 0xd7484215226bc341fc3fc7d21a0863ab4d72bee54865247cd11af211479cc36222e4afb345c9fc6797a28d9a7715a57d4c4795e8b03351b39112917488d222cf56b1e6afb2529c87f68868c9c68c9423d7b39489ae2bc2f4d122d129135c2bd7a33d8e45ce66a2247708b5e88b60a3c849a2bf1a2cf728d12a474a4c2864a769a2cf08e6b866d058abf959110c72fd226ba3b510fe5799f3986c1476863a4a2fd17193b42fd1633d8f1d9a8e9125749dacf28262afe564952b26aa9ce4afc764228eed0cd4e4ea11ebd31cbf48cd433d262d5522657f1d8692926c770c53066a8f1325ab3c1233592afdcaf71a21a24cb1d363ec8b344995481fda25ece42f8b547b94adb5c549f62f5da4456a2d47f689dc56c3f8ee44d1df623a8968b1cb7a7616c569829d1427daaa6b9c68e4f43a9ca56db55535e960cd569dc8f11ebf1825fa2456af4d7ada2e6a4149cd055507f76d2c769426b9d262888d4419c7f88b15194293531519668c535ce954d1c4c9da3459a3a4c524d5217a689ad5e2fd162a4ff5f95bfc4dd8e31d122644cb1c8b5f8ff33c3366a19b357f9443fd8f431419b9fe930c5328cd3b8c74d850cd5a26719a5e842a244ca6d8e4ed534d5a2919c89bd2c6688962877285a2126cd5fa2c22532688d12feae3466ec78e87f91ebd1321f685265fec7136478c77fb1492afdca19a9cd5454cc7a183f97f4193c949c90a4dc7166c74678ff0ada1ca51a2918fce5276397e344b522c459c59b35568c52a43f87f5e99a19c7f62bfc5ab3c3350d2853219d6e49abc929a24c4a8c34c54cafe56f9))
(br 123
(k 9 13 0x11ebd31c4cd178eb94465356397a09357b05ca31cb77c829b3c5ea3c8c98a17a8f9ab062e18f01435f62f47c98e5eab45298a47add1631ca90c18eb950d18e628a53156ef94cce44662e9a85ec9df2122bd232c70cd4589317298afcea31d230da386291f350b7948bd17aa39ac3431e6a5b847906a526d8af99c88ca72a5c5c988c59c88b12285132cd0ef4ba8c349a96e4c58af98e8106f922d6eaf21acf08b5b98abf9583b91f272f44d9720b947a0633291368c88f264816285cd46171d24e2058af911e28c8f5788f4d847d2d2748cd5cb2519e14a8b9087f2bc4d52acf0818e8c18c88ea058a2734f0c18e8cf80d2e6a8f8b83a90ab91029a8a18eb361a3b411633a958a2059b3508b2658b1d548929162962f390b77f95f2b0c223e2e23d171d06b1dc7f52845cd50e254895792d474579f65a9173547852e6a774ad37010459ddfe42ca32148b479173fab57a13657c043fd0e2555e1fd36bd12aa28992844097a9b92ca45b8858c93626d8b1d048abca61526695448c94ce4e4a93fc3a9029117aaf51cd58ee9)
(br 153
(k 9 14 0x45cf91f24ece4689f295adc33495b152a334b713ac57c838ad4b92dda3110ce152ff958c547ccf908cf8b8ff4257ae9047a457a3fda2c119a152bd304b722e305cb0b47874b34bd122c11a27caddfe20b25122184856b99b115fa2c3391633dd222c96ae422d1e5fa457a272809dccf2fda23ec52c0642304b933cbf11e5f9113bbfdca272cd17a4453966c7c1519c9dd9aff1ae48b3df2a31395ea0a2f60290939405a241482ce5250f6418bf47c45ca20ca32425e91168925729ec20d7a20d1d688c172c14549ca4e441912e95e9a30101ed8b112dd122dda2f9b3862c442de7292a222a4bd74c14358d1316220c2bd74c048887b0f6164d6891a23099a835bbe6561ca8f09320c8f8288323c47af602c108917b39828bd80ba62e3a4445f2cd304b71821c5463156e9345abc4e49188883828b724602444ad0ee66906b77c9252b51d4e45b95a1dc6895a9c9126b51a9438844939689ad4619cc14241866a7127506918f87d9331113588935245f2ad26a82ba4344f948a8d9e12325445015f8359267522c458c1222809f2a32dcd6892022335782838a44a113530a3582111389d43e4fb9aa228d14f829754611b053e56e835788e8899ac048e8e556be48e86b414e5abb0406754546f94695214af95b8711123bb040ba912bd061c44894a89358eea39ace482a562445191424602719aba4528ce4d4c220d35488c5147354e81a4cd246df3538850e6aaedbd5785c45fec7)
(br 147
(k 9 13 0xcf09ca3d0e3899eaf159515ca2d55a9c9fc5f95e20d9e16e60b44ad15a60932bf3fb1c3bc8bc0472be55a2ab0941482c058220a7ccac829de7ca447cab47cb1c35e0a7cabe4a4ac4497e911de7cab45a9a301256728c1808e577a5c1ca22582912986d688ad404910eee54cb1c4acea434f94888f18a5f9edca2d4d180abe234b2023b5f23e67242448be431cd1828a57ca64849ca414f957a3e4a2d4cd1deb911e95a2e77b145f8bf7696a6887c9a2cd4c92b404e53bd8a7f0a572852c04f94255a0fea54cb1c3bcf63945fbe462bbd1eaf8896c35d9e4351e3455e445391828f105425724e59a7f3b8b924450d7b091a24e9828493257c144e8d160a13012222fe4a80868abe72f9a9852c04ad05735a4448a647c9f64951184a0cbf09141a12cf08891d062447ca24d6af63891212ad35c7d8ed3453a6095535c52d1e12831095289d2fd229910d3e5119c8753fabddea3)
(br 165
(k 9 14 0x4a5df09043af6022f4b5345f3390ff21a7cbbe72b70b73153a136c57286296e56bbc62c043bd8aff968d124477ab4e584c443b53a2564a541445deff0ff5ec065a2225ecb612e90bd344e58285f47c8f8092b3444698a85b95fe4544445cc85cb0b12d5555b0977b04828a524df23e468bbd321f3390ff5e94324a9ca4da248509779d4212ef3d9163e526d75b868c05090ef3e4eb210c5478448895ab14f6e5888689df150bf3446b8ea22e509177c242566b68849a35cb0517a68846cd67239623016083bd82910ef84b5c549165ec05d2af11f809fe77862c4457ba5052728fbe4ff1caef298e94e4f92722665aff12d3f929295114586b2168b29bbeae3051d4043447787f80a66232d24a404ff608855687c9fe9b4cb968647caf3e4434ea56bbc9c91d10b4cc465aff5bb1c7c8b57f90d7787fb345fa44d70c7344ef48b049ca4ae50d75ba6a77abe2a1354461aef1393a5119a8ed15b1177899244d7868b51123ba65caff21631c52b46822443fe72a59aa3a394c73462301968729ae57bbc8e9ca495aef914a2733557c0642404d148476c342ddaef9216e512d49522223254b529568b96b91172bbe12a3)
(k 9 13 0x9cc5c849112ddf24ac5f9d45fa443153988982e50e290a0cfe3a46badcc10a3a727524462b5ca67149a2c16b2d16ae57f9217c8345cb050fe90a72f9a9821a96a42751c57e931065f9fc47c2d16109ad9ec3a8e293242968d19ca2a52909485727f17a9e9a26b2529088eb44ad96c2ddea324a3ecc13a64228ea1c44e9849113e492933053fc7fa2252bee724244b532749831d0896089b74c044065a17452a2612ad24a6889b4cce4b61df4f091336128ad1c9094f25e5b110fe77ba45acfe5addf39459314a5354947ca022bdf721129445f650dfe4d5432a71180cb452935809f2244a56788920a835783ba645486ba1bedfe244388d6224a13aabddf395192115a1063fce532e50ad5fc243f9113057e314b77c9394b5fe4a52125c50a144368e8ea831508d264a1579233977a2c359f20cda1be57e7f8475a26b77a8eaec7))))))
(br 125
(br 81
(k 9 15 0x222af20288a9447e72395422861237d1128445622ad1423e4156c73556a16ff4390515b1110d2aa12284653460b2704f8f8ad298769f2ad35bfd2220c888e23b4d6891fe0e68914c6b9aa848da22d15788d88fc05fa1d622951094452272a02891013f63e8d8ef3fe22ad52b1c09f99b7d0610283256122046f9d28fbfd0e2128ad3c8db44ac9ee27e779761246dfead488e91278292784a42df11e6f9df251de54c6d4a09135bbc8d9d28d10d455019a9fe7157af4778468ea834f8e5225fe44485af482b4488bbc286859ad8e729de3bd1eff125456b2768d182c9d2214244c9c93c2448c6c949fa778c72f49f3464f1513777a4268c455ec12221213ac45de243057284964f0d090ccd3e77c4427efd729521addf1b6b885c9477c6c1c4484e275869d34f1943be12ad5e927485390815ea12df46c20d122d50252c45a2b91f24158e11b116887ca3c7ea22868b19c9dcea26a82a73211051523bac64f0d222f92724ce22d1082c849ac5446c466637cff939254e4fd4454f8fb1d061fe6f91f0d3e4d1111286c245441c469e41482c55a2c74888aa4a90cfc26a57be623330d64795f2714786c6dae12aae838bfe6b1122a26a7188b440e3358d9430e33588be55acd)
(br 153
(k 9 14 0x20b1520b2503b446cd58eaf8a8a590ba41fe83304b946a16256ff35d8b1120a2bccd8a8a52e509334af928cf18eff2bdd217335395fa3fc95a422e4669566a62d3e227b22a23ebd748cd395fa2f4e514a6b99a8b2be4a3e45c8cd4595ed188a3c5792119ac785890a5c82a5290abc669d2c7848b927ecd1f290b5c959f268bfc9592b4853e1d4cd68abc9089abfcaf748750e6951fead09d2f95e8366b1e23430670d1679cd7219e8b31c738486791e2fa2c33ec658cbec70ee679cd9a0be479d44fe5648d1509578c12f42b66a54b3462838a3d7a671a254a7214e56af1392a5d21dcad66b1c1f282ddc66d7e56415ca737f9212bc9089fcd59a8b1cdaf1b0b18a8c78282f4d18a8d188ac4e918e5e91b445a3057f882a22c1058cd62a50d1b82a22d120a49c38cd62abd5788588382af41ce221ce422860ac7528bd3f468c45723f42b66af918e4d5a3152729091b68c144ae6a08357cad2a1cc4e92b46a0d8e0939a9d44e95e8368c459adf)
(br 73
(k 7 10 0x909113f59a33a2c3391747bdc2c521688d160875244ad668c133616df1ca74a424fe0a3e505244ad6692b1729157875294cf304398d1a4ae4889221f288b3e564d5113e55acd98905129689f2ad10568d1ce584872ac5051cac1105959cac51a226b3f7c838c450595b35ff1b)
(br 65
(k 8 12 0x8b19ac71822129f23e872bdfa45d1ef708722e7e2bc73958b915acd1ce3edf18e4864e0bd85b7c304df358b1485053fc9ce7430629fccf334ce314c1068b060a58886bf59a7f9387e9d3171d249d823f527669fc45dd22c5facf5791722e7f0e990a1266b3c444e98484d4a71166c7d8e4050543485a2ee910d9588f938671728f8b929415358fbf5ee4a43361a26a4fdfa42c7f96b36223362b2b18e45482a6b0d66905336167bc9c4147cc257a20b09222cd63c7dbf63)
(k 9 14 0x5733d0b22e90a5d2710b43b1c639be19b175784459ac722e909123dabd9e33484a424459ac7252df85d8c7f99e54d2b6f8244857fba43fcd667b358e0ef7f9d449cf72b0f6d71d2344bd82a455f1b1114b9161d27eae43f62ecd4792547c3a521848e988ae43e55a22a88d8e56cd0b14152bb1a6dbe1be3dd21414feb90ee37d1e0a96fa3ec6cd19a29dbe9b19ed78d882b0497109749174459ac7095b361adf0d76784dba4122cf4db358e24274ae447b344159a84a6c82bfdbe49c2fa4eb90a9748e53460aff3fc6e86631ee24e8bbde0a25acd26f092be224ac8b9174d63ef71119b9093363e41452bdc8fb3656c70b14163e27c777bc9dfa33c84c7c45d9eaf10b90a3e3f466cd62ef774888cc4b910552a22cd1ee66a443fb94d70fe7bc9c74867294888959ab34629727f8f8b13354e7bcae3603fcb6224d62b3726b1b1a23350963c7c1430563c9c13696c45156688ab354e222b9222cd8f89ac35ee1a22559a991627b99a6d85cadbe07ec5c668fd84c7ca6c722e26b1f0cd8ba3e537e884c7c8ba125374bdc6695e0ff313a87f20a9ab3d22304ef72876b3daf1b09b98a761365c90544613374f89bc949ac6c68c7d220fd7b94c9b19aa722285a2b5911f3f50b4a8895c9372d95850612c730602dfa99172428bb3c19eb7bf52a09996c44fd6690974884ba4c190b1c19b2d868869f325849094052b09aae49b4fc2e42df082a249097cfe0df868c73be13591832118a60c14d7271ae256af358ef39472b1490a0ad13f8df1829e9d2ef0e977bfd4e1373133466a444f62ed767c6e8673)))))
(br 133
(br 81
(k 9 13 0x76a12729a237c40c257a1ca68b047fa36929091da6fbfe86bd488475d292953a1af54a1d527394428ea929da2332d425bebd1dad15ca3c1bf014a8951729f0ed4891d4054ac74484faf42964e7fb1d5a2451d1228ea4eed1224454b0168848a3abd3445aa1268892b464e9f478952a49292d4149fc25bebd0bd8497266a7d062f4689255ec2431cbd84a1c9291d404ad63911495a2a524a495a2b911d9291146dfe425facd3bc7c82915495a251d7a19c752128a9ee4fdbf4f21a688751ad021bef79acee3a3f4639a24257b2518e86c464e17b092643a66a869068b7f9251c420e8638aa446e1a9923e86838b463649e4a913f422e6a2661aff6681d5be811be76aa4388ea24af73fd0a424939ef2537d22bd13f49d22d10e240893bb4ea9f5cafc48906344ed5c8a1852a64b588cb51516a76c6dfe0c2ad39483292b9125a7a4450e6250ca1c465a94bfc2b63ea18e949456d0e9241a1c4452550d3e41937729ce1224abd08b1d67e8dafc4191b3a4ee31dfe25c77a7a9468a5a7289784a36b90abc266e42484841ade5ad1a18d18d9ce3aef)
(br 65
(k 8 13 0x2de563f52523c66add7e4445c98afd1054fa3ec12564ae0ab739c9c2f4c12fd222a4ef52895bf59a3343f5254457e5bb5c3f4cf2dd9a3a5ff2b99a2c33c5053e20a9f3fd8afd0ff629335052566ba44fb047fade5618a22e632b43422cc24850d428ff2e499c755246445cad0d66ba44093e45a67255fbdc4584694b2b548cd415a20959cd9a9f0559aaa484b457250d2b22c1db2b5ca7c82b4582484849fee90a58e94151d3f16e92d0e13055e83364f534fc80a229286090d7bc9d7251d274fcfd3dd9a505474fe137b25a98a3e938988d16699e7e21ca197e2e1525eadc8105f4897266cd4ed95d8c50d1a8892b4964e3459a1daa9245733305f66a2d7edf)
(k 9 14 0x486128b86bc845bc25de2129b0875aa12ef9fa5c4da12395fe3fd094388726e424244a8969d5324252242bfd7e2229f0995fbfd9ac703f66a915f8b9424928b93fe5a8ea7c2fd0521e13174786922476a1448a046893e639d440a027fa0a769b4908a917e819f93e2148163c7536df0ff358b93fe8649c3d916cd11e6fae41ee5631e86ff5f8548e95ea5c95a2dae33cb91facd09722dd2ff074bfd163fdee173173fe868f0a911e855c89914f3aa2c45ab49f6687fa2c345fe8f222929bf4f1ff4348afc444fd3a52e08f252ff5eba4cd0e94957a4d5254469ebf45b5ca733066bfe223ddd228299bfdfa5b895b7cacadea5b1c16f0963a4e8dd4c938c75ba36778f868b7d372227e9fe3a5ee21af7344c76fcac25495b445a9729f6f8849097e9216fa54cd63d0d362428492172d0c2135352e220e57fa543463a2ddcb2142686c7182305d21a34317a62ba63a3fd092872172c6dde50cfd222283057ec9c4f99e334e97fccc314bda99351179ac159e045cd5d2bd395fe132950b7a1c843b5355c95350d7ae977c6dae7307ecfd9a33431462943414cd9afd3a5fe3fcf710a4c9437fb1c8693f6890119b1d63b7d3622e7fc6cf70d160b7d1e23b0d34415acd5b8ff8da2c4d88ea157208586c6d222dd1b66bdc6689b042a44969d582ff3f6861fe4dc74829fe918db1c404918484098e869a2918e84f17d1d2b4639a24d61a9166b7d7e117112dc0915fa66225bb1c5f9d22fce956842c85ca214bf08b62ba63b1b778bf1fe77a5dae93)))
(br 81
(k 9 15 0x22c4461a72bf430a122bd1668c140e2af245a22d438b459af91095e9ca424ed869f223a9399b053e5a21cafd3e43455f05a9d0c669722958e1273fd1268b1d222f4d114a6684699dfec7568b93b4b519b0d3e42329121c717696abd20a5287166858d27408e3053e522d147831d4a43572669d4849fa294cd7c8cd524f97fab4ef1f0a9828732a5f226421a817cb464e115829f24568a93a444593268c755e0bd82c944485d49522d15c8c74344cc9923ec7434468e2d1489210739bb444cc363b0513268be59a11246b44c7434f92b449e0a1847349df291115488e6e58482059a1ec6b48b1c5563e45cd47b8e6133558fbe4e57fafc50dfe282fd444f911976bfca0c24d126a8890949df2505febf48849e8288a530923ea1a92ff56842a2a399318887394c245a92984bfdca50c5c97f0d17a5f9434dce6089578a139cde2a11a4090a48afe4f090e9a4a7a31cbfa1bfe3aef20a50d3f26a2fe82fd549092649f99e4c5414457efd3fdca3b4bf8691121aed1493a8a4c7e870933dded7)
(br 73
(k 9 15 0x8f33c689caff37c7e89182891578fd3e448c144d5177e88f8290d315f363668fd18a2b59a44536f99889b0c74da447cab612434d13e482c5c468f94156e62a9c0ee63b35f27b862cfc6fb1e0a9b8ecdc3fda272905869f221cafa990923b050d13e63a56b362e3fc868cd7cb7d4e19b0919e1a3054255e19b053e5be7f98c3e64a68a1219a3363af923b056fcfc668cd7e8df84837e6ae97fb1d3743143829fe287050e982b1c1096fd0e0ad122282c34928e22c67fd0d32f9489090488e33166be55a1f331222829f30908563916ff7289e90d9f925ad8b7242c59b8a0c5e87050714889b286914c8cd56be463bfe3abf1fa2a4852fd3f828fd17f053e55e4a4f94147ca0acf1053e4e6bf2bc8284c9d55e282fd15af910a4cc157f636689aa224fe82fd05f6699e13238b357ef998866afc2bd9a18a66a64ad5fbe46290a5b982678c1454853357e2644cb44609434cafd5f058e862a9c638e62e552116ad6687cb354e1cccd19b475fccc314cd3b88b5f8cd19aa119a54ba4264e619d9ac51eea72fec6304bf18a5fa64b54ed04828cd16e73538c12dc715fb446087763bb5ff2b1fa7c8e5244505cafd3e662136852fc5f8b974c363a3a488a8221e52ad09b21ca19ce52e50a12d485909d22157f1d848b714172b14b104cd253d4c6aea1afc428756293963ba5feef)
(br 57
(k 9 14 0x8b145171f268a2e9122e67b94489ca3ba6c489ca33cc63949099f1753d0ca993321a98dcd164347ccc5438b850d1a3a5314cd4348c5cb9a2e3a3150d22e3f6a731155829f24c5097ecdc8bd0dcabf1fe1fe669ddf2554630d15397f5348c7c7fa427484461229dfec1182e926a888a77f845dd3353e6c6bf48829d6e3150b210ff4288d24686bf0bd2fe127f8c52f448afe86e98e87f29c60a1c9523a3f682bf12527b177ea13532129092a16f0914eff5fd0dcaef0a8c746fcd5ee1be5296ebd1de57b1488afc6f9115f89ac463ecd7c852b14b924ebf15e122468714acd5115fb35fa0ed344a75c8a766c7c8b9a22dc2356e40b34afa2a3a3464ebf8291f14e29c7766911115415fd7c3a5de16ed137c689fd3623eafb457e414b119adf53d0c1fdd22d54117a6698b333b8c5335435388b29c8fb457f637fcac172e99a89aba6a617aaf33ca08a0ba45bcf6a629c74af4b7a1bbe1205ebb499b1842af4bfa9c7c8baa639517a1b3e0a1ca3bd03290818b9cb0504ab34a95f8a4a87174cca75ccd429d2a4c91729d7247d0d45d9b117e83a66aa0bbc2d4ed8fcac958a777d0c1db7795ccdfed7)
(k 9 18 0x39484a3286a629119a4d94549d5f2b0fe3a95a1d4ad668669a23dcdf5ea3ca748c7c182b13a5225c891162751fd5eef1213a4cd849fa828fd414669d47ea12829c55ed70bd33cbf33435d7a853045faa60a7e8cf11ecd2fdf27f9de17a5f895a059af914a6695345c6d4889b8ec141b54e0d6a795bfdbe2f44ac37d22bd254d667c1454bf4ff091438f63f5092b8449331d1324a9d45e97e68a44d6ef578748ff4abbc3fd323fd22bf1de12aef1febf488bf1fe84bbd5a8717e669257e8811daa3b7e1210a6fa72e97fa6d8e1daaf06bc851d4f622122579366bba46bc85db0912a31d294d5d22bc57b04b9588639750d66bf4588df4d86fa6ca71356fa3d9af905c9fcaf688af37d7a345ca16ac515e6faf52a1aea90feef0febd0ed37d36c774868a3d9aff0729a2b91becd17a0ba7f688cd304bd6fa445e8a3c35a2af4787fae4cd1be91538488cda38d167abc20486d1d9adf4d8bd17a852bdaf0531d0c45d9a7b9be4c5fe2bc39662ff5f8df2fc6f8912e48b9f2cd4792c7c8cd0d71d8297c1fb173e51eaf9b844bfca719a84909334af829fe20adf2be2e8fa186898e335f2ff0c784842b35f22f47b99af931dfead17e668bd7b953298d11053fd1ebd3183897eff63a463e067c163aa506797e852a60a7eae43b8679dec63e45fbf4becd2bc334a919a54a2d7e10a66a2c7cb7d4e234fd3145ca14cd0ce633bbfe562f5212564ad16ff1ca4a8e92fd525784d55256e2ecd05d94a22bf45bf5af33))))))))
(br 125
(br 81
(br 99
(br 94
(k 8 14 0x1012e44259272a3c549de123132270b478a920b353bc3964b0b5c884b2489a12e540410560c9e1289a46831cab932d8484891866832131f1725848d418e2576f89f15e47c05d34f10d425221230d425924247fc05d229693952913963620c4894b4724e2962684b24e5929dc44c98a5b1b7c891a172d1d3358084ba4e6fcb437d223bd4330d161210922d22df8a8712bcb91dea50f9389de506169192ab496a529182127fb26be6b51cf78d81d63691d1c4d54789a47017495f1ca24592af21644d09a3bbe4a9b)
(k 9 17 0xa52648d10e20e775b08e508e52948d4a8751239c8c994a3448d92728ca4a909334ea994d95c6887b24226e4a7eced92222fd529ac92a46324c2121a7c144351b139cbdc11b3946e2a1a28d9a84dbfdda21c9b22a9111b8ab35924054a334a50e2b0aea749544c47d4fe2a8291f529d223ecd7e99c52899434f923f054889b64c6c4c47eced4af73087f99a8d1f27ea02a544aa4267114a9122350112a46a7c4692ac984841a021caef8988a9d501395fe993e8ae92742e2ac93b446c448591b0548895091224eac91de9920a8891144a355ec112576a0a3b493c149aa17113a8a926c8289b9289b88a727524a7ea229f2727eb954ab91da42e2224a4d4eb115c91157889a2a84a22831399a9357c93588a44426464d636263358a931888f720c849ca508c25794a6c44e528489ccd460943298a93388abd1a53d3f424571399a9531f3dcaf90b6f88dc8c8ace5fe9b12588a2a49511456ba7c9114566aaf127273154967623693d7d3b3d909454571529ac7d0e3f5151417ea2a1845188cd4eacd648a0bf435c44919ee8f8898590b47cae8726a7c8a1c2485bf6820df2a9fb358089abf44e5fe9b23eef889d47c9fa06ba1a44d184ced4aad))
(br 107
(k 9 14 0x10d4cc442554a2661a21b2f243070ea4cc45f22949977abc9f93f8d9054fc9d11f1b8193f1371b08dcbd369393f0ea9d46e6a772ca9aa36a986831a1a82ce482cbd07087528639ac45f224a21e37151594d64a4d6728dc35deb1129505318a88dc55119a87f0ff1b26a84a76061fc93a3c84a74ff7c827f1b8aaa52111b8ac0c83a2611e631d622f90ea20f1549cf249d3a8dc356226e9dc351b13a86a7d5ec91053f96211146c8aa0f294a9fd924f9153f51141448490c153a9f08124e0a236228f818b11fb292428dc15ca0fb1b23709098a827507da098e2ab113d5544aa661246d3908131ac62b2909bd7cc69486b27e7f3a9551128106b9ba55331177b0423c929124960e7f81929243051023a95a41482d0ce22871b40c92a3690a473f3fac4a5728ed29552484434eb293b49f8eb111398687588ac457c2c9d622a5778b150486cd4ed24a1fd2790c1448c3e8ea639f92148e0626a6399c453eb9)
(k 9 15 0x8d10146a542568a415729f22a3fd62456521732182b94888569ca8d949411632927227d5aa7c44ea27c95226e54cbbc4d63644450a232928b1b9084c91a3aa6c9ca2b352724fe2afd86841ca29d13b869fe892b53e48413e73130e61c6970927697a461c6530d125afa6b1572b2426c8f16252a0cad1358d91b9089986b25162c490a2a7c9624cce47cab5decd13e26a3060a948ad4049f88cdd2f46d273f89f3e44893f0513e72ac499388994d90913294c54949331b11b84a271177b449f88dc8e1a48e4246c3d8af4b4566a21a84ca486a13230a7979d283c8429d9256c6c9ac551a0de2b98415e2b3f4d8419010e22b26f48ab4d73f0b9419ee2b4d69f93909212e946c26713aa9cb2577af44f847d0b9dc054a28e4d53f115c84e6230d136f92bc44488a6df2b12e483115819117c972910d15891f7cab59a137212228ac0c83a227fbe49a89b2129d81892c25f2ad12926b238689b909354850d4fabd9223ca52e48694f3e885d154a1c55e0ea68c35722348ac2ca1a6a7c9239f9c5fe49cff1fea512586a12b9a3a0c212d1a2868c251e48c91abe1a4350949c4d663157f9270eb0d0eb21495729f0a2c7c47c960a51525848b89f32349ca2cc5354961a26a5341c85a6ad18aa447c852cb52528a8d0d196c2e120e32926a912bc85a6aff8aab43fc9124e9aabe2a4c54514e7ba1c1de6291242af868516868d2870b84b257adf)))
(br 77
(br 99
(k 9 14 0x7b222444ed74a7c90a261ed9ac904566a64b35fa8891374a347fa226683362292cdc669ef2b3983a91564b3646202336731127294a4a67b2626990c94a61a4150b40e4232433e6b01416262530b27e57c542952a7b83fb259b237e8993b505749472947c913828f93b4a3c1532911213f891b351367b2636a910a205d258cf66f84960a88a0522414ed2721ecdf9691310a39ba49ab3687113a9213b41d64b0510e7498a4e473242df2123fadea3c0ceb114f93921494b7c9a9da82ba485a361d28394a0afd07337cea28735668853449ab7cd276898a72959ac4d59b4781c451a20a8511f2537c91a0afd0df1cc794f86fc8442a04eb1152ae484a0689a0a395ee3dca3c4d03479053dc679ee99226246cf989317fa16362432b23684d1c84a429f0a39ef3589a470174af4334f74a61627ea79ff4b3a449532cd888e9334f78d9114547f8ff4c47fd0dd226b11125a3a6451e86c966c6cc60cf66c446fc55064c4cd213151be3f9093368e7bc6c3c99a7bc960644488b34e93dcb1a067b212334e94fc84bdcb74328e7b8cf66c6e4628f350df8aa37311321d4795297b2d28f2522a3a5111019a8cd1d622cf96d3c1fd2da1c8c15c6b46887404575291b1fe7795caca4a7f4c92d46d9f391255ea5217b019abde26ad)
(k 9 15 0x8a9f2ad1029d92b2459a7fb148da224c62a3fd8a0637cc6c4d51640c8dcd52b1556b243990721a6297a979f8588589fd52c90e52a5fec5047a14a94596f29ce6bd8d84cc44494fe4c87f5692546d1eb10ef1fe364953a4943fab562c910a48d2546d32c506723e4a0d7254860e26a52d09a0bbe36bd81b5c39a263f45eba42e622ad22e7e2a52312398ac4989723bcbd1353e662b14884d505a9ac5ae1ae98ac592732624c55234482aa57248c7324639cc49c92256c4d627f8d8fd4144799b0d2369c9d3131522b5a23b5054fae42b4e95c897c8e1225e26bd7b8a9236f90cd8d88db34c622ad124446df2c926e485159da7ce615ad189ac458a523f427d1a3ac366a20cd127e22b96fb3c33e7e4850d21b3521ac93fc669a311958c94d511222ff24a9090533e22b94f91122a90ced1b2226487b5388dcd5ef2b0c92f4f62571149483a23214fd0c335325e8992f5ae7284c9fd3e17a8f37c8aa36434f266a659227cd724a8aa3690b259f533984fc846494f3f24a9099e7bcec334ad648df539073a5112529aa22df679ef2b4182c4c91ac5164284b3ce3070b1668a96489527ca967bf45e8f22f52a7b99aad25e3c88aaf52a2f47ea2acf589ee344f93bc7c9a2779cc545ae64c359a99918e52c49932456992cf11a3353246d7a2a71b37c5764a2c74932324f657e36ef8992b15a64839cdd3edf12f669be454a92b4991a232b7cb73f090b5d09979079f9152b4e90cd6892b1112a4155307958ff20e88ae53f4b19a334ad4a8c51f282b3489b25520eb394ac66909334eaad68c6d26af))
(br 73
(br 87
(k 9 16 0x28a7fa123fe72254d166cbc889fa92884ab65e444710e2c920ab9264324b988a2ead1a244468c15727fb06865b0ca88a1a0cac583a2c256fd869254be120d19cb3447847d4dfa304cd095609ce87458b8689cb294d51724a74a2e26f7121a19114a4869f32509f326a60cb051ce87219b911192516032112280890aa59268c365e21a4a642a920a9a952d12529ba2e26df0c168860b45722644860ec14a84c8d194a2e535684ac5c203458bb451e4950533488890ae60a12b82b04cd4a92919a3ac4490a570568860c14c972d0c254ad668e5222d15ccd4e2242b92226f91e56b244ae22cd1214f9112570515b294a87f91f052872972b051a1154791556b248a9ae4555acd20ab95492b121828f92430538c1c4e5018ba0ae90e59491725695486224860ac124220b013261adf62d2c6287c9c61237d0919e213559496d82c1e4215a90aa4f939482a427c9ca6893c8b2729292974bbe261defd11f351fa37d073991f051826fa0eff0a9649211be839c58a255823bda3298a81cc62bfccd95a547f90514f82cd441ceb215ca7c62be43360a3366ad188ccc7c9de868a9449a23bc7c8cd888cd8a8cd3ab4454d52315162a535689df130c533552458f93b4a568d16724a4f91a26099b050953a99a314cd7c8cd82bfe560f95ab4468b0445509779fa9a9357c811e6a7188b355a11e56aa4a0a6a9ba2c9aa82ef0c52b51629c308e232a3c8aab553451f248439cf4cd77c25931b)
(k 8 12 0x4244358aff19246d1556b3441d721074be0b2160888a0ec51fa88a0eb9242c120e8b9f82658a609295ca5e6615ac914ec50812753e19d1ec111e222b107b88a0f210f7054fae606d71be45dee3dd1e10f091de54c4c889f245552cd8d866c453a4448888f14268a76724442966adf808df3dd032227cc6d5b130e6236f92371177c249a833c6cdf2b5f22b622cd5a8fd44488cfc89a23330ad9490d76a0af7089ce4ad335de444ed29489ab5a23f529226ed13948a270554c6c236fd9a925768549a31b3f60a1a26725c5693920d07a19fc56cd4fd272ef88c0d72cf))
(br 69
(k 9 15 0x1ec3f525446668f10b5e9252672120a9d2070d62c1c3be0617b0317a2f62a88ccd1e2f5030779fac10ef66ab59223cff5e98e3642454bfcc12121931b454a8a6b237faf490b144ae224854a6487315b0358b35bea72165391b6b8df2a54a11f1123683847a7e23093348da0e26b331df0388b5d6a1237e90388b7c9288f46e62e91be47b3562cf20e454fd2a51e5146298477a6b150ef31682316a69ab34a98d812d931b09643cdc3dcac8a9fa809ca3f5933b0c935e3641c8bbf676cf1ee3dd1e13e485933714f2b6f84f9aecf838751fe4ad3da2b24d78dd4c748c97ea4a8885e993154451e3f44694ac5838a519a7535cb7866cac89afb26373339847c5c94a1b2b0fd838e922efd67cec90a5224b079d867c1cf71ee67b7e563f464a3e2f531fa19ab122a88b24bd47ccd063051127e669eefd14e7b9ec6788d668cd5490d1cccd628cd7ec1c48866a84650a72868a7fcf47fa25923bc7ed14f71fa3bca9648fd3bd32cd56c6c17b4584a2229e1a14e4dd4f1c59f150cf66c366a0c967c3552444a2c358a33c54b343259b0d7eb7e462b4494e97b9ec52a223bd825e899bbca964a3c434bd4d4404c986b14ae4250d40486b25eedf0c52a66e3d8569935fa9c6e26af1be23cdf3154a226c121288a2a4ad9afd246224c5999ec193154e4a61d44c942c966a271b17a3f54a1faf722e99b351364a3d5e454df3fc84a228aa34bd074bfcdf91a1c445093088da54e98aabc37c6fa54f791a948a9237e9f242e22111859de14dfb235288bbf4859fa8da4b0926b1521648cff1164b344899a6f87f2bcdf468df1d2456366faf4a51be8d9a88f11f1137e1653d471394c94a5323d1b77c4d5ac7)
(br 87
(br 153
(k 7 14 0x405150ef3da0217b2984d0c8a8c782876a132917a469db05a1b0431d921c57a2f60a1f27122666bbd5a0c984bbd1f2511522b350c75862b2918f0546962212ef2a54a20313287214957ae90cd649ca8aa0afd0c91febd8a89519aa927c929febd3460adf0ea6292a6898e37c588df909d41fec53d9bf054f81d5a3433f59f1120a34622445291be66d451a19282b95fa193154a490af490c155307)
(k 9 16 0x27296c4d2b14356982839fb231113f4e996a52928fd17a64ca60e495110e994c5e861fca1b3cc10fe67bf6473f24a63853e87398b90924ac1212fd919051930d95bdc4251544ccd3dc3e627391136397b255689f31c589a25e9c472b25822543253a5ca7c66a0ac77e8bd74c9c7491e6f91137e9e4845e993292726fc4c5487bcb53947c5ea611a5290e5e99f3f41c9a9f28693919e5ed14f7a98aac250d9fb7e477b07ba7a7637c538973f2528b8bd2945e9a256a1c7495a6fa7cd63fc9c95864a74b94f98e8bbde861ee5327e212ad304e97bd0c3de2e8f04d61acf95b7ea6054b253a17b09445721ef4363ab45c8f72558ec10c933cca152c933d3a444b15c8f733d8efd192678c9345fe324cf212bd32884af488a7d72df9196c3f47ebde2e1bef7958908a795b7c94a768283069f395162ef71625e8d1529053f90520a9f45def27a184f64e59deefd1097bb0433d3e3dea6a7b7e46730bd4ee5213e5ec564e31e4641d113f4609fab13a62e095468c141d632911125a8ac1d6241e4244507669d441e563a64f051823248ab060e20ac120afd16252ba64e14a9518305a2c5cfe22b3b20f3f48477c8c306425885166cac5895a609d3170e990af54e4acfd37c4d65694894cadbf0d14128b2919268cd51f177b838c448bba488a1a95b7c96a42958308e666c8687070b12561a444415159ca6ab12562e63bf59f63))
(k 8 14 0xfd216c11722e5829720f03182305075c9fc09d81b5d621be735e8f71fc5ea6a88b7d723bce90a585b7c40e269ca2a19a9d23e22749fab11294d5be20a9f2f5d227cd114b35336224347bc5d037eae52ecf2861decf2f66620e4f1fa971cc92a86276a1bbcf64788f314bd13ac19e8c11ed12d7819ee1fa4ae1a88ae45c9825ec242e4c5819f22650532552cd172629155ebfdbea7046c25be22449513097488291aa1092c1582415fa0c53dc843dc162220a7d1d43d8a72b7489ac8462899d3ce93ac45be9f5c8993b490af495c1466bf43361a1325e9930d4062649d1304ba7c7e0adf5484fba44548aa737b1be37e9ea1c9cf740e263bc88a46fd13b50525acc9c2b90349cd67bd0e12871da45525286e54c91a22adf4946fc4d7a91125769fa2f61226ae944e22b92261d49fa8687889153e47ec45322671164b355ac7))))))
(br 129
(br 77
(br 99
(br 94
(k 7 12 0x1393dc47875475471b0ce7ba82e912b4ed4353cc2a8842d4674bbc51afe364e430c75ef2521a98a3a929151471d0c251c94ce4151d496364344e69f1d1518ec95ee9924a43446e82516a3255c89caa30d7f83a642929335125e7f87d77c6e62ed0bf47447d1c64a02404c9b0cbd463250128698c6d3220298cbc8ed0d5a2829541545748568bf51b264b09)
(k 9 15 0x2ba451d4043184e9ae761be849ac5718d1a15ceac907d18cce7b83ac7497a4a1c4851d662c92ba64649ee3e4c9438f7828c91ee4163646d052173b7ea968223a82a95a21fe8ec6c86ba5da3a4cd4142047b9d8c643b24416361478dce6424163aa519a1facd3a4a226a9ca634344d0e4851944d3782a4dbe4150d4743f6628292b4ed318a8d122695b7ca38e99c86a3af720a455059c92b4c5438e89b9db1547424e6e95c15224550d64c6d32a923a53e0a4154a4742064a74c145289f3aa0a0e93ad55254148b11848a51471d0f7436362147ba964b0510a82895d54a7a8e668f3314e433a361fcef3d91e933a8874147552c45a21e4a1a1d050a54162253d1d274a51b64a8f24aa31438d8ef918750eb1113e49c16561d49d27e4ae97692519a5523a20622c519a4add2446427509cc449593bb7cd489a56a1a771d3588eb344ad439aba68e121a1cd4909213acae168d125475313c9462172544d0ea56fae44ed3176a1212f98bb48aa4a98b7c4de4698a4b093a8f944497a871d26e9591da19117496f50e62ed2221e5458eb448aa321ae7244c8cba66a244d18eb7d1a1ac212769bf31284f23dcec8488ec45254c5da285314e5be0d65b21297285a2755293723a92d0c3c9ee445d2ed1318e8511d59a74b7d3e444c91255286b6494f9ab7c495f288b444266e9294f24b4398bb50e28a7922acd2228aba48aa3aa9a46929fc23b253c90911ba09da88cc52a06184d051d2631166c2c76a3a13eed92bdd32ad))
(br 95
(br 76
(k 8 13 0x10106ac90a392b5c1bf1d53845c551d5490922a51613230ea84909649af250a73de7691a1618e871d51a0480885c5511988b527610e16d79292f8ea3c9192f8a92b888670cf118ebfc64a023f51141d2f145a8a12a391830aa280d165642444e232b14688b244dd3b51b5e4a146c93f495a022a5932f37c858c927e9642d165bcfd3bd0b9fc46624bc6fa5f3123442cde42cae4952f25edf50cc6a3116324df42e7e50ea3118ec3448ca3222519d63a48c85a0442e2a2060a3a8ca6f1233fd11aa90b8e95c58902934885e9026b1fc3f6821c63a8895c4466f0b6b8791fc204d64c50d3790924abd254aea322a86aa5931b)
(k 9 16 0x3b4aea31a25ca346b992494e935c96b124a74a229f0fe6f88ec951e42a4c1632550433bb60e2148b19e2222c67748e547492b254623ab924cb1212c96f8769c4a09da85256324b191bf49a9230cf2b76962e914b4dc3254743b78ce263099fc44809374d531648c99585ca363adfb898c4d4df3b53a43513123a0bfcd711615d2b31649112231d0d18ea3c888e247a7d6a04ed5622d1068c451d4291e9316a9f5c9431ff312829288b9aba42d66a35d31929c4a0a2292a5e3fd1198898a268b9aa3c89a62df589d41f472cc5621256bac5d24947696b071525aba4e21625499d1e0755a973113b476b250a26301162485354c50d54b25be870b1398d61aeb141c58c951e3250a47476a748eb444951603584d848520e6f06f48c95021032585831a34378c76109d40c954ec951838a03350855cc744d4ed95ac44e8b1458276322764aa34089d254a91468185892a048ca4a4953b25be1be8d3b48a8df0fe6a465154953e37c92a2a67958676bac5d33b1ae72a3a7ba163951d10685539720424a78da041d636d14291eb94982e65692bf495ba53e10b33ba445a763463697a4a8f37d6305116399097fa466488b1bd092821c662b534442d3e2d5ae4be3a103414d5cb254792f4752507f929da7108cd04a2c264676a160e0818487526e81a0b949888121612c9131428e31d28290a460c6851c63b0721a8a8ae1c438b463a29cd110242c260215c2054e43531a99bd932f13b4c50b15d22204918e871244b0aa2a0a05ca15106b6184a04408de859092ba4593255192526a928b99087f9726791a7c19dfe3b5732b2130111ba089ac652146d1684a4a48486c94a0a6b1b5ab5dd2bd))
(k 9 12 0x4742627522a8cab562cd23a58ae43fa1646431cc5fe495194e9072773722a92a8492a33430e73158b2452a3a21c8eced7229488ae42e53e488a54d55ab166846e6283a1c92aea83cec4ec494f263a19093fd1d135494f33b358ff10e4c8879d99662ad6482063a4051d4690127d4a2544a9ed933b41486a2a82886b35311931b8884ae02336630d202818ea658aa7222a08ad539234153223ca357c51cec5651186a648d9464ed1f0592888a94455254451eb111b84a1a4363a4952b50c86a370b88a656a1fc254fe424cd77c6c84a3a8a9154452a0c6a742546ff1fa8ca1222e4a9d088a37155191b4555a4ec4eab4a392ac5923f49920a8890a4448299a3c9cb250ff1b4ca9c42c4c52a66c4532b56288aac48ca3b431094166e116872c61a5688b212accdc870fe5a9cab147c949291e2c52186c1c2648f98a424c48f20b3f0758abbe8248477a62874141bd2248cfeb19287fcf49193da0a1ca0a550584c6c90a4a117254782173545a13197f9391173508f45a13258688ca0b4127b0914177a7f258dba57ad7)))
(br 81
(br 107
(k 9 14 0x19eb52e47f9734316a6089f5cc9c92a464851d26ae93f5253a87eae4c1828fd4959e2d47fb041d47f8ea0ab93d89928282a6b151399a9df2110d9ca0f1d0c12fd329a8e977c8c829321fcbf414cf9a899415fa264c113267ac5df2535d2c21a9ab26323250d8e8c91355ac3482a764a306260ff3bd825f9d46097e9933e66264cf0ff8aa3a2764ac923a908c99287ed051d24b353a91d4c91d67afca093748443c4e6a82a3ac1a5a2c4fc9f929354fd6a13a465fead1197fa9d921358ca7435890a326b4ea7c3a91a589150fb19475028f07ecc62a07da0c55054d632ff608929fa810faa913f929cab10d69f5c8571029a8fa4d56a495924353223b3323a99469ad7e1fb254644664a6b1625a9168f24a908b18ca744d56a6490758c359f3b11e4c85716a4c8fa6b0faa75883fc9416d0e3bcc6a71252d4fea55c90516a3e8633bd4eb11fa7f91124aa777a6582102a71254255a7f0a78cbfd922928d0fe35a657e09d325028491d44532bf0730fa6b539234145694f3592ac4435159a921294998e94755caaa734388ad59f1b)
(br 95
(br 102
(k 8 12 0x4c482c64858e93f4d7234843fcd64dc3b8cf4f85c4422e6a24ccf7cab48491b8a8fd3a88d9a88b4ed134843ac6df244c92cec2049992c2c44d264686b4cc6e0b550cf112489ac92875a1c2d3e43489875a1d2c82c2c89871a1c6d2622d0b46d1a1ac85b1cff2764591150e170d11242cee2350b359434c4e31b4cc744ea12275093fcd621b4f3fc86c4d162621328386d3c1ad33371254cd0e161d484b3c1bd2a388d6998d837a9c21313496aa98a862a61acf106a1c2c4c88ccddbe46509a19198389f264858e281929ae76c9)
(k 9 16 0x1cb1548ca1c753b46c46992678e94957a24c8d2f44697ae508d6788d5eb263616a4ea7c24a814e8a74ab244291940af420ac12f440519408c2608e2c935a36770905ec9676264ff8597122d3b27688a4b0b28298a22ff4f8cf3e48cc148d12540af44c6764660a495f233c99a4e2313262829f246e8211b3188bfdca040c6e8685a4c85a7c67aa49194bac871495024c5febd10b3a88b226754ed1ac106b9d8ff4ec752865b8d8a1bfe16998e9f492a3a24e264552349446c748aa3a91bfcd644d1d49464925a2b3c8c840c9506464a9898a73de865b17a3248ea4abd13a9938882a7c810a0ac2e59291d6faf463902c98c93521b274546fa0a9a9931928663a1b1d469ae763445e90213a81849a2cf24c2ab1340943648cf474a195d7a44d261531350d325b1a23e6121a28d2aa8eaf48ea664e192752f4a1a62997f85e993191925e93271137286aaa62c984a36766b8d9254cd3748d1b24a48e1a8dc748da2a2f48d20a8113ac98c92541d1b24b0d8ecec1fb23132ef1fa88cdcd6ff2369292713459371118aa462f64b4f17a46d2564cec50d2524b0da7c74748757ea221d5052f4276aa99358e944505222749d4888812f64a83a7c9c649414451d116c93a97a4351d11d434eb5521a41c5532ff85a4424b1d8d8c649485c74e5828486168da27553948da167690b5ac74ea1ac474d67524a2865a96ceb0b07d2d63a24a7d82ced3e0e59da1486a4219e4a4946f94e858e853c95ca81121aa87bb7e3a465ca752160fa42d232535a7d7ab9))
(k 9 15 0x11d2944644651f4722a11f358cab562cd2968588ca3a8f29e76b920e116cd5389db344659a9d226ff56b244243fcf742617192123fcf31d22a17284cee33374788c93ba1c248ea32ff23a3da76b95388ca3a538d73b83823a4651da8ccc8ebde7645a3c7f9020a8dbe76a1c651e50c8ec64fa12f3b5c9ae26bd09dc64fa6f911689113351d5a91b085b4632a511b52c757a09daf6330907b549161ec64c6e86cd5388aa22848738ed2c50c689ce3b1b17a2f63246d250d64791a5e9931952886a32b124a86b259a2f42f51a54c6c5e9930d8ecee0e2371133446e2272a941f4cd11ea58dc74528ad51d9ab124e8e835cbc8ec6c4c54592c2e12bd7789d07d5ec34728d64e8df4948e8fabd23ab547d2c34492a05624357a23519434d62a44e552b1152544f73895142632bd47cec768ed1ca56ad66a88a3a1a2b1057488fabd19a3ead4d63949d9193ea12245dabd20e4463ab547c6e26cf035c9437cd667c745e90252c66760d6cf49c878d93b21c55d679dc76161190df9a94aad35cec4161268c6c20b27998a5689112f50584c2e6e03eb3e3a8f1be4c51d4d5fe679ac1bd5a53c6fab4aba9f19999191193e96c67b7e3a1193ea348729e6f3fc4657acf418c924a2b5bf35112689154750956a34468849516fa447d5e8ad4e54a37d931935cec1dc997f91e2b48f67c6e261dc830bd939ac44d9e1825ece4d74b17a345391a31d49848ce51d23a68a1250ddaad67c6c4895a2675751d438ec2ddec7)))
(br 69
(br 95
(k 9 14 0xe30713b53b7cad1330d26286858a744c5bea93e8992b4810e558a3c8695a9d48c4c8390b748e9304778bd3bc8d9dc1c46676df53941444e547447c2d6a23447a64bd085c8d254ea1d5b0911e0c583a0462a3d3e20a27e228509d46992df5384cc742e905475324c51943592df11a0ca8d4888f4f88d2665643592fd3a5521fa92a22c91f24d6229d23d5acd1262a48ea22998684cc953a2a492a74ce4844fc949dc3492921495f29d8388e8e94966a4dd3388a7c88a6426b1974838a7cad92af51ed722a8ea3205ec2e132313d5157a23d579a92b82c65d228331465230b142ccf2b7e9372629ba27331335450b33cae22ff0d74c87d11e9126295bfd62334ff11a41532959fe26626910f77fb94435be4c9fe3de26c91925e91a3243165698a45331d11717a4cd04fe4de1645cc94753567b5d524747f9313050ee510e74982910ef60b254e3fc47af48d22a9923a8b932932aa988ea1f2511d5263dd0b24d32cd1313a97a46909475113f4b2aaa92a6f0b4cb5c454f942511aa909748c944446cd5ae4dc3e6a29aa17731271398a1d5b1b)
(k 8 13 0x88a658ab51fe4add2bd13aad060bfe567b1824e8bd86c1c629821199b9ac829d30b5ea3c7f907479224ee563fd5a2b4495199fa46870ff95a322c4a523298a1d5b3b6492b20b196088e99252cec4dd9a8ec158a2944ee33091528c9199b89ac351995bfd7a2943d888a1e36c913b414f609ec662e1031982a951ec522240849c6449bf440926c58291910efd236ef64b041028f929196088bcd4529fe40855236d7197485698c7f26e8f2568cbfe36bd6ba9c23295b7d4e2a4a58388f41d1b6b847a2242411ea59ec74cd8dbbc3bd358d89aa168f46e22d71ae3363a0a59099b1d77c1d6a14edf09cc66768f1065389dbbd0747b3562cf))
(br 95
(k 8 14 0x11118b25132fd23adf0cd2e5fb2f18a22f353164a2b5bf1324288a3a4846f98256c76e21932515a9ec7532324e542464b34d74762f4324a8889f2b4c966925236127f92f18adf14e4c95a7fd0d078e88f41dae6b1d25683fc459e26ab919afd3a60a314fd4c899304ad13256b34d70ad486822b63a2be631d4cf8884f9c48513ac182ae44e888a1488b0505264b6ffa18415627113a852267f87729d72c11727fab48999a31dfe999783ec4cd712576a8288a3ab983cac5889d0feb1388b542892a6a82a743aa3ab52c58235cb54c892a229d2e55a26e4962eb921cff092c5cfed7478cd6fc2c959a2345ca2656a1fe8eb043962250d2b3960a3bcc58ea14102c548a654e394545419290e3960a4cc4c2652272bfd62474a0a6a88a3ab906d98a3a29c770db43b1b3498909358951b6868728637d092c87f2351f133fd5b1b)
(k 9 13 0x7e98a435054847fc768626ecd21b1d3fcd74b062a659a4760e304cd2122b59a64a1c62a3a990c548c16871b0ad6498a2c5820758e87588850e172582c24959073891e24b434acf67d5c88b8c5112c182d0c479ac7b08ebfc62c35323143dae4315727fb060b2b53b5c669ae4e88da3c2b446d9a8fa1a562b46694a8f89cd4529434ad9a23c8e9f31b89aa44e8ad4d484c4450ce71d8dbbd6a12597bb5051073be5e998714849da189d89c441ecad23a8fa187ec95ae2b447c46264443cc760f4b1510d6d18e83b6a31d839190be6b9fc3abbc2b49d7689d689c6232b13544435c75de3bca73b50544441521548a723da31da192523ad123a98bb65641509222b520ad111e4d5252235156bb6271b5cb3c50c83236ef1d21fe66a3a7719a834ccac106999588f344474eedf0ee998dc4d5210f1934435cdc47925424d18dc4c344ed8dbbc608ed445d21dae91d220c4ebbda3113a868c459e1fa274a1748a1609dc3389f3fcf68382cad72c7)))))
(br 81
(br 133
(br 95
(k 9 17 0x4ebb50526440af48897aff12517adf3dea621a8d2f51628e81275de3bc6fa4a47af61224ebd7fa0c478ed4153a6384cbb498af44cc45fe9f1de609323446fa057a266ef8990d304992a4748e946e62bd7fc7431d0d3444551b4cdd26fcd51a2a46fa4a84b1d0d6491124e0a68b7f9016391177b04494df86b24ea2a48ebbcd167888bfc6fc048aa4aef0a2996028e8e98aaa4d1127888651d498853a8a15458ec35323444690268925638a986c7431e6713152495a237d25638a2a4a9986c9e0a2124150993c6c1d68289c1c8ca1a1dc6b23c89b1e0adf10da3a3a4351349caec260a424c777c944263683bfd7a910c937d2a689521929510237c8546932d12a442a36839092128174af67e2744a93ac906fc35924557a750df64884a3b253a57a81192428bd8a90d6fa34989252631b3a57a688471fc6fa466f86a6516264bd0bd989d4679325ea442f50a46d531d778948769bf313ab248ea12057a3a44c94764abd07d2627b33864d0c671d4ae9963a6c1dc76b1cef3a9131d4639a285829050ef428a90a99fb460b1d1da6f8df409de755b88e92d768e9444ed939d41824ec964f054f892a046f8f68527e939be832b44250d4750a0f73b82893a130592a44a78e999a4a23a92bddbe4b496c95da751225492593a7d7ab912990888a7ca191f88b1c8ea5264874a87294c8752644cc9e230d7f92913f3519212b114cc343a89f32532c77e8e95042aae99996a3a6831d11b8eb3c4095a234818eca44c62a92a521d3331d33f13626eb71b8ea65de16e4691f40932a911d409514c9230d041cfd72236914991a0ce814cb444751a1f51f43532c7133839fa123332132792a7e0acd)
(br 99
(k 9 13 0x4253273252828df4957a0a6a5334914cc9c72a0256a1c2b4a6ff1fa50e1213ed11921bf0956bb42955afd9d868c7468c048095976ab64e0c9444bda9a87093b5fe6b1a224aad679be22b414cc5c95a2b57adf7f8ff2965c6668290528a9980b7cef131a284982505097e8889cc4460327998f7183058e83b64a425fb49109929096fc763e2445eae4a50a52f4755c8d13b63a4a4609d48caf612730ed5c91f23f4984a1e86494182569d65b0124af712582ccc999be829ef1d89a3c8d9fa2f64a0ea82a948d21292af63a4047bc94d1287132124963a39484c050f376783092f092328ebb419d6e54a644cc4dfe1d4872642b51a4093223ceb1d2022650d455ff136fa6c7694a669725e8bd4453646515424cd22ac111926284a6d7b25445222f444d1a5ec54ed44422294a34bd8a99b095684b5324a6671328294a22ff0ad2f62a4b94339c25ca2152523426d42445727533c688284ceb74da644c89b92af44443db459e0eb415eab63aef)
(k 9 15 0x27e44a944164227da2cd11d9f93f7289fa5a729f4754fae45e9a23443351249da29f8f8728faff11b68a949093e68b360e6b0e62f5fe434bd202d193827da2cd21a7297aff8391d325331922960327899dc44cfa52894c1c41e0b213449fc359a47c849da1be0f3f1da4164e15266cfe0e9f5c8991167689fb35330d3949f9d222b3383af5fe8319204ca2c64a3a8166cfe1a729a222c4c916e51490e2455024c4c33f8e884a628522a996490772a02bd7fa6c505ca1fe7d26cb9b8a3a0a1c25731d668cd0755c88d68c7434572e59484a51b8eb448489f252a0a0e2a434a0a2440a1a9b3463acd4c81d3331a34384a0c20506a52328393132913425022371d689f4474e54b884c74e542ae496a624fd061d33f46e3a10992a05ca9b5ebbc7ea0a23efd4149f9aa4227cb911d9493220c774860ab78691d1369aaa44da532119a4fc8b27e774dc35924645cc351314a276a55ac0447466c356f056887ba13254743fd094753f1923a20c47a46122e45c8ada2c25db1f10647847b26a620c529228f4588b1732d121a7c74c91224b54a4b50ead3bc4c94a32282910ff949f62a1ff3f2530d9688ea94b990c1d7adf13e08ca7c82b44e5478e534506a51064360ecd44c729522b4e56883a4fd37d3d0745a6c74a224d872cce264348dc559aef5891323a446028f41c52a1226f09888669d49911247a963aef5a8d12b51322683080a4a8ca9437d2268c75094f891295168f1014854b07232252e5898a58e88ea9472a0612ef11b212e99f8475ef250ea80ba5074589934472c948e9030977a6d7acf)))
(br 141
(br 107
(k 8 13 0x14b071825f92b050c97691947464c54589165396a76cd5fe4a45f99341193357eaa419a48a2284b25fa152c909522ca95ab3dda0815889fa04b129c3ba656ecd16eb905cadd0233532bf82c345c943609292631d263115b8505322229939b044251abf7e8bf2dc5ba9c5bc249982b942d4ed435093a876889849d5295b840ca43f6524a6128d0878aac45aa52594224cb417e9554f6229960875234505faa510e8c93586ac458a667e8b784ca4282b70c6338d68ead6120d6b74a5fa86a659a222752049923a4f623091323354e3eac59eef)
(br 95
(br 100
(k 7 10 0x1168ea450d18e938a0aa4a0932c766bf4988398de956692d1bcbd22698a4e3f59a75a084c69693a464af906f0998fd258e475310de3ad05f2262a722dcaff2428689fa14911cdca08d4893c92c9c73335f309)
(k 9 14 0x21a8b11a4cb1cbd0f9436262f5fe9b1f23e6262f4f97f8bd3e64e7d0ff5eae4133053f58e4161a25a44e82992d5f2cd1de8891119af93a915434f90e2d11fa38b360a41492893975a2f96790d3f463935435171126a4eccfa2be45498e4cc84cdd160739ab35a305469093f486c44505520cb41525a249ca4aa61b0524e5490d4c5553aa4a334a928aa0c9e0af94c89d8f989a133720a7c9c421499494718293144cff7cd543fe2a3461a24f514ec8b829417c9272151584d8d7a91088bbcea44445a2291253094684259e910ea1d59ecd7c8a0c1cf9116ff0ef3091548c257aad21a828bd7f866a4cbd1221d59a997c8408851368124a915e8aaaa3271224c91acd6893b12c37a6d530507a2bc919384ca6d52102b51023a8e2990e2d166be67e122f93fc68c5443536850994d8d1468995bb341230d7b90d44df221acd26c9ba460a525317faa5160ff428674ca6c26c7d4caa49ba62416663361219b0568a358e1a2cd19a93152498d146ca4a09415c95a0818a99ab75a9d45696a549a2cf075408d14687fcc541429413e4428e72548af48a8ea3455e2a5362d4a0a62756687f85d45c547ca1a750d62da14919266548a65df1d0bd42a2a222ef20a7ca4c8d0ef8a90abd17a409f2a9898a093c8516e5ec549894140aa5fe4ec2f612ff1254257a852267f87533c7faf5df15044e6e8b468ff5057aa94887523a2768582adc548414d73b0de3dc4c98bfd0abd5c9251d4bd0ea469053fd095ea14212811c57b150b5103415eaa53617241d317fd4c5b926771093fe524759e2825abfcea57cff5ebbce6e5))
(br 99
(k 9 13 0xcd1f27eb3c4ca124d4f976bfc19325425fa2be9b21d27335f27ba3c4d5090a5a495f417e8a54244495a68abc3a9094399ecd7c860952651dc495094cd2272c64d1828fd282335f2273492731d829ee8f0849d4d67babc3f4f94164a68856b3612cf4dcdc5c94a4c4cd4250e4e555244ad9383a9ca3b0fa849da4c9edfe10d76ae4829f2cd1faa519b0947832632912325bae47ea946495acd1223f4f956c9caa85d2aa8984846a6a7ca45da4e45bb94faff35c7c33d1fa29192dc52a6c4894b351e90d19f1d4289b549354349a89986a444c81f68e67a6d5f391a31d0cf8cb960a0fa4d89b5e9355555a135b0ccd532f26a346a2152892b6aa4cc99adc7c345226693626d7a1233354b3c5ba4e11a890c6ad478750eacd4dabdf22aaf92ef350c98c8f95bd044e4f74ca6c2ddf2a98b72a532999ddff131554be2658d4347d337f8bd1db0d1264ca664c5daff3a85ec551123e8cbb4265db0d111506aa4462b0924e9c89b5e89b54be52228294c243fd095eccc5e87b52c7c24b13335f24452984b3d5a21b3144c5697b0910a9c8ad2f62aff72893227330a186a275b06ba1899a4909506b68917a426b667a6c9994a5e90967ab414b5584b463aef)
(br 103
(k 9 16 0xb52f6a6f70d15ec145e8849da68ab5221a33549d5e2b59af91a25a8245a2f94257a1a27699af956c7c7c9a28e8bd24a2f5da913945a91d3ec343ebe62610248af61243489be59a17a91324ad14a66d0c3e562122ed5e96b13a9891152a516a54b35168f1097c8cd22c953455e21a728737cc94d15891323a4c5923444292948552ed89be43463b05091a38829f66f095ea6c2f63a51464cc4469524dc749aa0a86b35f22bc568a964b35fa1f272b24b50738c881215363eaf612a70ca3f4a93791d152c9398bd344d624abd3e51317b09099a13477cb34272f9649253457b1d3181cb193f54b3b10e528bd394fb1315a23d930915a212f964b341933b8487d246263e59a17a7cab4913255e6b06f7c872c95623b509649254257a9ba984894b3b0e55ec24868b57cb343457a5ac7517072221f4a7334ad7c8d11a23a9f43a932cd08968a963a0e586a6d2709b8687d2b492a45f31321a7c8f9488fd3e55acd5891d1368ec34728e594a3b092d611e9176be57aef)
(k 9 14 0xcd32426c7ea6ea744d930d19a9508b0c6a70c69b9b84d95a63898fd4960e03a9929b45cdc6488b4495a5047b4dc4c47864a9d367ec1d9af91f284909434828c976a1353a1848c15090ed829fe84d0d361930920a84cdc3fd09648ff9fd0d4e54c951f2ad08b0ea3e98c7b30a2a9b0769930d3e4c63e6a68f8993913b1d4c254d332a69fbb6734320a92a8a2a68f4362b1983af48285297af94166e105aaa1a3e909a1af5364342f4cd7ca0b3720b435385ea451d2b42457a4ca6e260a524c9182d0d1983b441f5625293226484ab4aa91e359d5821628cbfd0d1413abe452ab43a8755291a284d14cc759a3fc84ab491122568918ec943b5fe86a127511d4794b4749cbfc9cc4eaa86be57aef0c98697a192897c91d688688855cb963e434bd21a7c97a4fcaaab6af68c747c97ac91fee5838751fee50af9fdca395ff0721a3fe723e47ccbcff8ec4cee2f4979cc6897a4167eb91f2cd3fc3e5fe3e59ac911f39864c1d4320e7d7f84ed0b05212839febd5cb954e20a7faf4d1226f921a41cf73fd7a751f24bc38abcff5e857be457a5e9fc15a31d10922e1a10a637c8a1a62ff5eb247fb953644c1f57aff19a86915444ed2f5fe751029489b10d5aa24ea505314c8b516b5f1424091b29265a2262a7109a095b98a6c84a2ad15ec742f5363f5724363a445290b1a9ce64c536bd848714c41dd073e972c17fb95deb7)))))
(br 77
(k 9 17 0xe53442fd2a5492d4257a415016883a8debf72d4c668869bc571841c633155e8e54359210186abcff5b890a2a751327f5fa2c3456e1d4549032926446933314357e394adcb41868f095ebbc77888a72f9272ef2b44cb442729298df222dcac90f621a479c4479d44e4ea7da38711254251e869d4ae1d47d272ef358a99de753faf55e264479d45b1ecb783ea1a84c44848ef8ac968e63086bb476a127c92586b250124ae53195c808ea7f5f90921272a72f90f9929d24960f5320a7c856be4839d2bd84872a028168890be47cc1dda6312d838bd84bbd9f4b17a23432a64bd57882a02bd679de1f44768e2ba65fe24abd246991392a532ff17a459a217b392a5330196929234579de67be467c064224abd28e9914117a72a6672ff19254c3a8fb395e8bd3a52f4cc04bd95e4a535748e59cc162a17e2f5df474ec1ad7a948bf829df5b24aa0a5e22b2f67dee12c720a80867c065a17307035a059301908cf07522a9933e027fb261a13a2349986c05a21353a9324053982d6c5b9ac47425a759aa3aad80b3d8edf17e2a4e90ff436765bce57a505293b842a3a72c944057ae923adf15b5ece4c6212ad2645155da3a3a2f40aee55eafc5eb3d0b2528a406ba2028eaf50a54ba41231d5e94a0fa8d0fabd0fa9926a1f4a19196e755787ccedfe23475264a5132404fabd67ce58ef7)
(br 69
(k 9 17 0x2b6728aaf4c92427cb348d192414c9729a21fe47ce447c557b190cd49bbc43526648829fee53bd82d7058c355e779fe35c455393361aaf21aef25aff4481d4d70d21a689fc3f926ff28eef3eadc2a6d60fb29ad83d9215bb5c3e5055b9f4485f282b34fe4944ccc466ca52d09d434ea94c84252829f5027fa1b1549afc7f9de3bcea6482b652ef1351c57a64a3d5e3248d2f4991153a892b24752659a4884466294a34fb4719a8a8f98e95a809fc7c9fe988f9394fa86a4d7e57cc123c9a8f96690d6496eaf16e60bfc4a4869d56e4c87cadc993f90749526bf2523fd82ef6bd2c2744e99b293fdde3247c88d72bfc3fd6e60bbdae405050d732ca42f4c68f26a305deff579372748f1caff0e57f9ec3bd223e87fb95ae935fccc2b48f232c99c868a0d6e2157ef715e20dfe5f88f14f38abc38bfc244a53fe6614a5ece45eba5ee6117a3a60a7fc544cd39828e97fb366a4e41c4919caf414b395ec042951e4ed5e24d7f052724e676ff8c84ed1241abc41bfd6e2dca515e5bca4872648ea7299a8e9377b1c6497a1528caf60e0b72a5930d31c6495a4662a1dc83119489ac7f9caf5fe0b78698e5ece60a294bf13b90b248c96ec780843522bf25a9c8a5909452733586b24488e95684666a8f26b0d6490d8eaf5eedf)
(br 61
(k 8 12 0x5caf45f91d83c84d10d7449a2276d73257f0d23e4ce0e6b9572532149d7ef909e6897a172bd6f8af678c93e4bd3456e1a22e57aaf15e424f95eb3c4a952689095eb7d0633c4ac345796ef90ff60972e56bd9c488b7668b75c85e992911a299579ae33472a1a4cabc6897ab914b729f57e630f993864aa5272964364f111ee7ca1b255f8d113a7fbe40faf95f9ff4b1058689d7cc9d6e32494973210a95f882b356e64c3480b44849eebd6f9dc5e93a444a0af572275f24e42fe3a7cccdfe2f490afc5ec9e1a4b51d264425724b5394761abd1824365a728d7848d117f093884299b094eca4849093b4bd57860a750d4cc9c4e6522b4e58489d7ccceb621a771fe5ca1abf1825cce45c99e2e4ff1330d5fa445e9555f99ead1825e9291d4bd5f8949f4bd67b945b9825cb5e96ef)
(br 157
(k 8 13 0x37c6bccc2a5f2cf3dc5baae34484af5be2fdef5317a678bd346322f4c14695215af919e7ba0c809f2d7b38bf33c4150154b7c5fbdea63e4bd0f75eb7cd71be10242ae47d5e932bf3196c6f87bb3c57af66a19ed115e59dbebd8c8b1304678df48af51a1922545ca448f5eabc1053dd23355e90168b7cc655cf715e1f47ba1572bd23a294af37e02d15b9ac2b5ee3fc15ae91a23ece51af7418ff3dc378ae7baf4995f8a94d49ac640de394fb394ce9e8fa0c8f8df46afc6888f5697ef91392a63e67830cd4a94797ef7258c92f474a4a415be68cd4345821a2f94255a8d17a4e54a7fc643463e0bd9c9f4df325fe82adcd6c7)
(k 9 13 0x10111ef72024e5ef5320a7b8bd2dc4ca7602d119e16a8f5ea0a7bb940eed70af5b8af5ec064e254bd3445b9ddbe15f357bc34648bd424f7679272669398d5e20466a74809af273dd6ef90bd8ea529789cabc4f532d7939291af0916e5ebe666ef0c905ea44a59ccd51d7b8a526acf2668ea6a4bcafa0af6024bd271274e59ead252b72661f4919ca82bd7c848a132f49c4bcdf8c85bc7cdf68ccc67a5e275bf3982b1c82a1a202652b57a728bd18c5ab3df2404f96383aa0a9515af90ff6099ee50f967aa5ae33c92af47f9f21d47c9fe719aa4d7e2f46f98c5f905405bf271fe31dd241480cb5bea93b8af2c48715ebd264888d7445397cb3dde1730d192f9394869a22e486a0a84a457adf0952f4ae499351cab11ca68a6472b244a92237d1e83af4c6af15e2c466ad4af7c8b572881688808ad3fa94af1f57acf0ff3b97a3243bb5df24a50d2e5a2b71925299e5e85ec7ccf16eaf7c85bc7ccf2bcdf1cad18284e56e7d0ad9ab7dfec718e3e57a678991f2bd1324e90760899122bd579d6722c4b9132c1112504ea4ca52b733dae16329182992f4cf72bbcd74b)))))))
(br 133
(br 77
(br 99
(k 9 16 0x24a8713f43e621beed8e8949da4c9e5ff4b1be2f5db211723f53ebf09f4092b4954a26592cd0ad948569cb294c9095e8b917a4cadc92ab5daf71a27685b9ca5f4c911495de2dc5696e495df4b30925344ed264345725342877c951121254bf442542ad4384c9faa928650e123b50925b111164cbf51b98ab52a3b4e50a28ed98a13435690f1fa8ebfd6e610d1264eda18ed2e4a1af4a68500875d4ccc5faa97b9111325cbf4265531b5f8cf235090b792bbc4365288a624c682324a528298a664a253250ea52cc612fd66c8c1e44cb356e2625cd2e2243c5cc443361e7fbf4668fd5cb7e562dc66a13111095c96efd9b8b9076c3d6e2e5bf2125427d72cd1095e852ae5fa1094957a76a7c495db0f1fee55bbde8673131484f723acd5b8ed46c76c45723b511438215116883abde4ab919a495437badcdf949373f484a3b2537e0a1fe43ce51ff2b7ba0a4acdf3bd9ab719a6f90d8daa532930f74255a084a855a22c569934b5bbbc2b51d3951e5f99ef79282dd162b5a211ead4cd2c52d6f21426221332d414648ad266022e6221d4c9868ad8abfdbf13)
(k 9 16 0x242949ff4317a314bd478e52625893574af5fe0e6bd77c6c77888a54b164921404a962877c6c2160a58c947fa529d892c8e6254d2ba1ba57b0f0953f92e1d2083325170d7ecfc1cdfb0f077cc4d1918e5264d139c6c4c95a1cb254c50d7e90d4d5d2f7588f705698491a86851cdef2541c84925425298794315151657137bba43f8a8c753134509918d73bce71b5e90f13e2868595bdc24a98ba57a46ddf09073416362b5eed15cb3c339fa19dd2839072128e92333cfc8e854b251d33926ef09948a3a265928b8d8d12f48b1326688f42a7d1b13e262b12629954bf4589162568ec8d7a20c33cad1d548a1c3446bfc8f16ab94fba5eebf105949fe2fd054292920f538a894a568120f0d66886bbd093f42f4c2e910d7eb36464fc49bbc7f9de8b162394b17f8d7484649aecd779ce364448dced291254c5df4b08b3088b8a8d11db2b39ac40e72995c141fe8b2564a56a735eba4415726892512594ba5decd878e520a949fed12f41256897a5b42886b459a394879fed11febd39cac2e482a3b0d668869265b26292a1a43428d124abd39486b347fa76a0a8a5159b2b39a7c6693e4357e5147ebfc4699a30afe4689a2dee0e9878753261a8b256484f72c6764ad4394a0ae527644c505d2cd3abbc414f7a1850e630f141425073f74af52eb70f7335063dc5ca8a515eecd398c520d4f253130e65ca7e4211345b251d14545a5a1cc899dc89a2e62992568e87722d932912166c161a2568aac48ec4c90c044a64a86bdc50e5286c15a22564f8689214fd0ce641c95bde26b11291531d7b84fcd48893f0d7eae59e27441ae46286f44e1a58a2c9509ac34ea4c84cc365682a02d1023b3186a650610d64c84f789aa57edf))
(k 9 16 0x4cc4dd133be123dce911e899d31112d83a267b9d31d7f9211e4e943dae0e72144ce93dd724744cdff114844596a6fc348eb44648ad8ebbd9a1167b9bf0d07720d9a22daea91fe6bb94395622aaad66892cac7fb95eed10d1668b13a42c64acd8787d14256c252e162d13143a59aad45bbe5237cd13bd0911e3958a44444e2b411cb29475a2ff0b13a61ed70771be7ba0cd78688abfda212545ccd0f262a0c6ddecd4c909095a5d3e549ca3dda2b904fbdc7ecfd0f95886b7e26cd35e0ab705c99aef5691335d622e4cd5a84c96a58a0441e2645dae3bd9a9d111265295b91512db8c452983bfc21afd66cfc848ad668ef7fc6d163249f1171630d92c4c2dcb12b65234494a3b0d4cbfc4ca0a56a4468894a4ad128a8ea4b17a58d142ae4414fd22ee94f8d12d5324a53511b98c5d5acd7b8868b12b62f134244b4648eb312d61a3253a4c55acd6fafc5ba1e264a0bf5fe424a51ee4760a0eaf721e86b947892a0223a72c95ee8f1821725bcce22ff11d999fe2a4a580b7e264444393266aa48999a33499c4e5211268b3532b77788f214222ff3aa0a66a7d7ec7))
(br 99
(br 111
(k 7 11 0x218d6c926486a3a21d4ab908d8c8998aab48aa1a9483aca5113251d35adc2649d9ca3a475529311d5b8a90d6ad64862a1d4a1932f2568aa1296d051d445321d31d074cb5393a94b350a51d2819a9518eaa59f0104ee1e286735d0a1266730d5b93521b1b15127487a6f1b499514c90152ce55305)
(k 9 15 0x294fa1264750282ae4879debd2964a22282ae4a9295a31b14a3e4fa1b449992af0c95797b1584857c262207564abc408752060ab92943a99238863489021ee8552af64a8f10946867a050520b095c9523dcaf07543c30a05ee57c948b0ea87a03095eba4748ea3a5113e48d9d2f7469110c3395286b23d1b3a57a2361424894e72f9928f91f27523a4d5f23e5ee8d1ee1fe863583abe542a56891508f284e93a8e95e88f3a59f4f48cf784ab4325162f64a24c8ad04748ae1d4ad324d68b0758ea2ad17f939504d107fa2cd14298a92ca445892c6cc2bd7c82233943d16689d429e35ce516bd808a524abd0ea970ea52b35158490d0811c57a509a31528f091d297a4b0f0af27450c6cfa1851739828854e51d23b3b1d4274ea23a85a288113a7592ca4369164294521f2530af5eeb715e56897b24e5444888a5082e59c8e954bfc0eaaf8894118a52c46723a4cf54c065a4c52d2624c6ba96882aa6a32f2024a60ae906722caf7c897be6022b6b724e0b390979275182c961e15e72ca4439294c4bdd065eff1a2a08b72c2af74a730505ba2caf308af679cb018a9311df25514569294c541779375bd74505de5ecef5bc541d68e87992504f956b36125051527688c3451eaa18c44a4e3a4e4285df418abfc1cb533f9262f4a9396721273921f514461b05082438e516f393090a435394c44895b41548752b49166be63648c2dcc34142446e8af92528d8855bc344e5515063621545315d31d14324d5e5694a43c8eb34851f2615bc95ee99))
(br 87
(br 69
(k 7 11 0xcd1bec503e4ea22a7572a3d7e1d59ab108f222446366fc357e11e7566a643fcd624a911d51e45483b95323fc7fd548f56830ab5d2bd1627b888c3480b143ea1ad10d6185eebd3a8bd3448f3a55ab710d395fe7c877c34f9928e5434949fe2661b4b8889922a9699a7516e7d0bd4850d848bd7f9f26b8d835c35bec9)
(k 9 15 0x832b4c94844c8ad67992a912f87be45683dd2d922b47b41af447925444f656858af4c94cb9490a72878a0b363623cad265ca3a4df2b4869ca994a86fc14ed0df37b24479be74ac4244e53261a9954849ab42e506568eab71154e5fe996885b1ca6495a570ae711927d1327295a7f15a5ba0c24307878c92b6366f5ed4c929320c53d96f4b25c282938db35f2162e916267b7c4459a994a8ad3a458992df0cd748329ee1a33437b3cc93ea65523e5051beff16e4ca843a99e6f8b141480926755b88dc14e522a829ca6d2a29c9d5330d6885c9ec7f92586a647f9eead0d67badc43532568c93dc6c2d4ff8095a41ba57b2b25e9ca4a839d225e9cbe4bd47868a65071a3391a3253a65217a68cbd393a5fe0cd4ccbc4cce482c945e8ed67ba61a3950d23c92a72b70ed54847c057ae97b84d5ef2b2570d10141672406422033b1624ccadeea90997f8a9a86752661ad16f8e517ae90ff689caad1a2728f99c8728c986a664a1925fb96222f5d27b0fa2b44e5fe5c9d5a224a7d7cadc2d67274884b96223e64a8f17a7c9ca17b09496430710144656908cf24c86b25524350521b013fda2dfa58c53344c9922c505325be0fac976aa4389222c4a9a1a918a876992909ec749f4c23b552bd0414eb53a18ff3dd053e83e8ea995083e926752461ad117a6288d648ed548d10ea64d059af98d98c6899221b2d455095e8d13248aa12869d2bd218ad2dc92a3cb911e4e52550ca50d2525eba61e11e74ac4568d13aadc4461a6892966a6483848c364a2b5d2bd12183909888264f70d23cbd92b26963449ca1e48935505393aac476a34869a266a642d8d138af43099a9ca1a1857a54b2416b559ea8a2a4abb36822524c9a3539ca4e36ef))
(k 9 15 0x3e54f3fc9c95a25a7564bbc829f2979fe2b4abb25de1fed10cd979397fbe44e5a22bef966bbccf1b10a668ae19af92f4d13bc861dcd13be8e1052659af912966bbd260c6f925a84af486b448693994bbd2e46d253a4314e9948f9345fe344b13261b3915c9c93994921272f98d88ac94209633986d1d170f09ca4a43d9a637c886a524a6570f03398d0a4ad2eff688879fe47a1490a5d7a53c15d7aff23d16f71ee4050518c3190c959ac8099a64a4c8ebdc498992189d649dc6487fb24d67ba2e1a4450d474a0a528ec5440a1b01116b3a1b05276a092b94bdda2df1a2548a2a827d77899244e54ac5889954be4264fa86bbcfe55c3e91e4161b4717a1d4914c9fd1617ae511d86a569923a215ca2f49995c6c4764a9591b45addee21b052624e9216291e0c69386c0448445c363a2e4c515794c3656f76fafc0ad68ae62217b097483a4ea72952bd0bd489093b486b44eab91f2489ca68872be532b1068ce5f2ad8d884a0e748e994885152e92863ea624add27f8da1abd0fe6888dbe55a236f94cac4688ad7685ec2486bb5d2b9878f94acd150c5897a2f4e54789aa3d2b56c942c4bd1625e9dd2b9293515af968842952bd76c6c7695226b0d5894b26b2b0c63b6568523a9aaa44d5da975eba5ee2a4889523460a7bac44750f26aa1aa275768f73b55268ae5becf)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 110 (by decide) [115] [121] (by decide) OMA.W315FirstRed.r_bits110 OMA.W315FirstRed.b_bits110
      OMA.W315FirstRed.closed110 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
