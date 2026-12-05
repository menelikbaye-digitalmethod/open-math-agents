import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2`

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

def rootR109 : Nat := 0x2000000000000000000000000803000000000000000000000000000
def rootB109 : Nat := 0x800000000000000000000000000000000

lemma r_bits109 : ∀ x : Fin 218, Bit rootR109 x.val → x.val = 108 ∨ x.val = 109 ∨ x.val = 217 ∨ x.val ∈ ([119] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits109 : ∀ x : Fin 218, Bit rootB109 x.val → (108 < x.val ∧ x.val < 109) ∨ x.val ∈ ([131] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed109 : ClosedState 218 (rootR109, rootB109) :=
(br 123
(br 135
(br 91
(k 9 16 0xa4a5623c426228eb167a0a1a0a964a09b7ea95250d255b143e91247b566213276ab476b444a5413e8a176b544752ec50d50fd95b168227ac584886a7ad5768c5295a28f1a22b5aa3f484c7d2d4758a53a99cc8698a11d39b169a11d44901569cdaa19a6a98a73958789ab5b212b197fad9cd1e2848b19a52a5c85a824c6521e35b8e886a5c7ea4a3c4a18ea25316a90911e50bf54a1aa51265f273659314344c93a78c9478a1ab507d0e6894e823d9af15690118298c3572d511e4388ea24f939b14a6125508fd98ca45363a92bc453e528e8850c13cc94b5a6c35373319a8e88b2849eab5aa12e4c9a27322d8a2b4f12864a3344963ead045aae62b90eb458989c2ab438d124a793f4e6c5298a6b34a494d98c7498bf478c95372311d7e8ed212fd4350a3b4ad928ab3c50d5a88ca7a98bf41a2851cca9949e3255288f15a68a4b292629ea9a92bc42d6a70d66884cf466a1270cb51d0738494a4b5c2ab23b0d629312a73d21a98d3c4f6024f63a16b6398a94496c64955acd6aa0c3369e848ed1fb4123b390a0ca553849d63e4ed6688bb3478af63b3d429010fda0a5b1919a7ecc443889194e641cf54a334889f3311f2eb12e8bc744b69e08faae834b12d88a3b539ec258a27ea79e24dc744a6970927e4a50da5bac94858ca4f22c4194c2a578b364ab3)
(br 101
(k 9 14 0x294cd2b44c59ab514ab919a2957273062a62a539aac569825a860cd4f94761a19ab12e4afa9457c867185cd3666b598a6c62871912fd355225c8928739893b86d8ce34d8958fda7a77310cd435624356af94985ac6c4a61266d2c7ed3d667f085274d53163a304b3073a6a7695166276951668558bf4c5848f929aa0aeefd0459f65745dfb3b27a9289ea633b163177ec244cd1798a4a9ea331d528c508949b55722b6a5a9a3d94a345f2b122e22526b922eb366a3c4456a3549ea0298bf54a504b553c5696b3318a2956a1a4ab56cee3a14b59bf4c5071b05fa62a945593371a1ab58487338c434f1405aa3ecd15290d4cab4a6ad44a502b366a5c495125291d4f541264d17c8a6c74928669ed43292e44d9164b8f70d0fa458f6d50f94c8c11aaf9468d53d94c435414069a1ab015289ea0268b34509a2fd43480a7ad57c9ce66297090b57c87b52b343a96a52c75663044f612a50a59594d2128ca959b35444558a6ccd2e4f51952c75c6af)
(br 89
(k 8 12 0x1fa7191d569cc324e6af0738497252c9ed4dfa2e4af609fc264e649864bf43a902c13f885d3c869317ed6c9ca227ed4d0e304fd132569fa734f94c8e875a1299928c92e49292584a3abd15384b162227ea9c249aa4aeb6088ea632323a84d4dfa671fa4947e92588c257a10d4a6970960878c9410f29a5a46fd669ec8e91931484c348fbb58227a8eaf45cbb44f612c58887dcc50914910a52c66a71d7e90b1d65e8eb4258a66d2e4a4343f61266cd46294115ab166c962e8f0996289ea94b527a92885a791e4e4f157af44793ec58e8c521b1749442ad5d61114a50e8518b4118b172228ead4ed5c89aa4c7b1410f34d9296a76a7c233355053db1850ca69e4f55a0c2790c276a85fa871da525314f54b8ba3d9b1b)
(br 87
(k 8 14 0x86b352a3354268a64498e6ad1c675b54c117a68875af491b364a21a8932468b35fa0f2919d6bd21a21a931ce6a5ab24919f2cd5692524aed4344957a2e5da3ae1b39608c11f2cd1f275ab4404fa86ae5aa53060a54b5141928cd3c67ad5bc82b54a345f2731c2e38f8a78cd56be4eb304e3868c119248d9a7319a91982e350c6c7ea4a6687d435823851b434d53c447d0d3ee6a6ab2425e5286b0448de23edc2cd5690d212fd354999491372591b347e9da869aac15083c92e78af43f6a691b35a27b29a234c97c9821aac93048da4a6ab34c60a58b846a94f943b344b8d152af43e4ea5289dcf5aac93984494abd08d528ad7cb343c4b23866ac94991d12e4f5415354acd305c68f)
(k 9 14 0xad13194a6f110a14c6524ea1afd13b88a4a8f09d88ad4869294350e4790d9c886bad0942b04608b588ae41c2c5418c143848d8ae115a6aae4324c57e9316aa94c13acee3845698253daab91aa2b6d34355a5c95362bac5c98a0f962b84eb569fa18aeb6a89b24aad4c49ca970d2d63853ac560a1ca618ae12e47590d31572324ad2e4a9b150e538d8529d618ab1c24e123292bad82831d62243fa957a29592931c23559242492b858a24ae121a7ec2582e30b94d8c93146aae47ea94a09da84b06762b429b548e86aceca6c575b4d1eab1326889338e364646891e71cc5fa435aa23ca10f683079338fe9b928a53f4868a13ad56d50e64663a7584ede2532659a4d499c75c2ad648991a668c443ace1568ad669a31b1d66691b50b556a294294e629507570ad398737199c708ab888e1568ab7e9aa530e6718e129c6c38cd344839cccd37c87352a3d8a31462c44ad23a7689ec8ceb1c73188b55721721ee1a9b13723212434d59884f525435aaeb9c886bac7693b86c250ad31c2435d62750d1d6d53d8e121aeb47a0d829f)))))
(br 128
(br 142
(k 9 16 0xa5314528b92568fa95aa4ad8b4506f98d4a5c97a62cfc528a56a97a2158b1b08b6a9fa2f64a2e4c52ce366f95d2149991b55946c524a579c2cd33d43370e63155214acb0df1b669113f4a7c6c4e95a52b7d5638ccb17afd37c32cbd3169a314bd7eccc2cc28e9ec52b6a72f4bcb42b425d4acba7823e56fd84865a5e66156a531452a7670956ad6f83552ea719a52a3612ea16aabc8dacc21636bd0cb628cb11edf5288d9bea56a852d144ad1e6fcfc529d659c6d0aaba086aaac579667d15a71a2c57ccc0e74d3855a14d5e55b7e6ec90e3ad8538cd12ebd84cbea63f492ab4df29ab90659cd4a2149737c7356847a4ca7ab67358d9b450a69cd6e658ab2f5fb5304bb2d4a2157a2bd9ae39585788f5bb3456b24b912ebd99c645c8b313b8ba4ab7529332762369a11b55d3d3b4e8cf2cd72f529a3aab596166133a6aa596f52940b354d35ea242854ed171beab52ab592266b7266cb10a4dd4b1b1425685ba054b256685694f2f16652c6d7a09756b2c47d5ac90972aea6a0e764bd3ba98535366f1369799adc9f9334baf5aaf118a282399528f5e8a78882768f56966c91662ac814bb1462966bd7e8ad0914bb144fd334daf429c9b36ae5aad31aa7e8b73167e29455b1462c445596ed516e5e98afd0a16a93762c6e8217aa329a29aad628d55ca7c7e8ada85aaaf04baf43c5368fd354a15a4da5ca16a98ab79983157a8d0a0cfd0aab136f106f1e2b79fb54629ab114bc3569afd06319a42a967aa4c6d4e152788bd156b7aecfe4b23)
(br 145
(k 8 14 0x64bf4b2af4254ad286362b4a15bb542365b94e8d11b212873d6aae4a193d4b5255b92d1423146b55c953d8da94608c15292b62895b145193e4bb049ea9a90adc5594d24a9d3f56e9b1566984f93673468ab12139a367ab96acc4156a560868a54a513a55cd423e6955c957a0ab2e682a32dc55cd41dcad55c958aeb03da5e2ad473514b50557255e855ab4518975bcb415af9505572562b845396627ec9236a54b41eca570c955a236a514b2d4956e0af4693d64c6dfa2e4952b426d6f313f414b3b2dcaf8bcf4254a1578ad5bc95aacd04e4fd5bd051a046bc5a2b713a3f5568db153211b4b56ed116e7ea36c55285ba36c5708a1ab455bf45793d53c6d922b440a548d272a0a845595ec912e4f8735593b53b1414e8da6aba909439eae4aea829294927b218baddaaf5)
(br 139
(k 9 15 0x70c953d24a7885cbecd388862bedc21827e95b2b64d1419662d15f61c7433ec14d3a558ab2bcc1294569eab347d2d922b447946bd8c8bd78cd45c9c63850d2e4708a352967457d8a52e4bd788931eacb12e38d4aa714b4788f2f4be334f527a9aaf4e6b364cbc7e8b7214fd52860ae4d332452bf44e55e5bb368a0d35cc358a3043f556bd2967d8ab62a947e9966086094ca323d7aaf9a94d0b9a6bc45694e57b25ea8d19228a8d097a2b255e1962cdfac97a83f48f468cb23d2eaf12eb7192b3668c934cab26a971fa9aa4ab35e8ab11e55a5c52d0e7aacd8a38cb9296ab3c4a6b142ae4abd0539671b38cf1a68fb16ef192b344192e648731f681a2a361425bcac92ced56fd52d04648b7668a6bec51b4d7211ec93c4649e3450af14e2348f57cd592f516e399c63c666cd4b8ab1e2b70a37d8ab28da6b99894508728da6b96085bd8ca338c25c83538632422866a735796338d56c90ab64856d1440d356ef10831cca3a2bed4ad5)
(k 9 15 0xfb0fb92c7c33e5a12d569ea62a7d923d4bd315571b21a192f526628c8592a12bd8c8d319275c3464bd46f8ad37dea10a39ab4df70851b4ca0aadd6c50a326e789f73b52853b4c53b25ea324c157b549994a2add670af63f351a63152d0709d6c5a0a5aab25a579d63559ac98f90d4b44de8a274ad92a1a32e5aab15e968d55161a27633e5aad2cd9ac98dbe419e37d674547c7aa6b21147251730d16647d1ba09f216e519671b70cb5421665ec9499860a7ce6354bd518cd2f5671f2129a9aa5ec35f60997a99a1a2cd5291f14d52c85aab712152ae452a3e86af5e20cd43526ad09752b2c5490d4855a9f276334a63d4a50bd8db35263350d71a9c384eb33682538eb8fa4284acd924d4a08b36787a99a8d19a97a6a9410ab36688f1ccb37ab24166c97a8b724ab366b844959a23c599ccb9848b328c2a68f9aa5dc2bd8ccbc515725e851b858a2bce192853cbd70a5c25a2368b0d5c859b149aa5abd70bec2ccbd70b265e3ecd31d670a4abd051566fb70b14699930d09b988c934c11a892b572fba2b563e137869fa629316aaac37e8a758c570b263711))))
(br 142
(br 140
(k 9 14 0x13f27ef116acb0cd2f56e2a4b9334ed6589fa855a3b4ad2f51f3926e2d4cd2f68b2528aa6a7e4c478a5e9edf23e14152c9d962f46694a5ea3cb9979be2ace392c2493853a2ebd0bd99adc998b176a2ecb0a28b9d645cadccd1ead9c8cd2d4bd12e33e9f3314e5192715a73498f52d45ea145364ead3ed4e5e17a98ccdbf0d1725ac8f14f354944592353a4b4556848d5e428b333d2351891a6d2e49c2156f23538b1c8dbf454957a2cd230fa75c7c97cb4a68a32b72354e8aa0c9c24d5a5985baadd619ca32dcd34d9733f5ac4413348ab452acca995647ac59e0f546ac4ad24e998b19ba9494a6e93a2e45c4bcdd4aa16588babcad11759a142ce822cc8f5894150bd42cc8f2ae822ad4223d62a5648b11226b4c44895e5693354d628f07338e46b31330df53949458ba859a12ead1c6a726c1bd36539ac14b631ccd39594554c0ca9734e8b5b99a3c37d2591acd7afd)
(br 134
(k 8 14 0x56cbc2d4c5519aa569392b511356a7270b52f4b9518b92849b6a93956ccc13a5792e48b2dda3ae4a122ad2e459af5be15ab10fa92af451916c519eb969857b2c998934ccd345ab45595ed515edf6488f28c33d5b2f1f27599e59c6c4cd3633d5acb059abd9666858a6ccd67c944489dcbd2e75b55423ac979be9b0f93acee4b93f6b23626daa49c3e4eb3ba1497519964cdbe631664fa2220cd32cd5a6a8eb3e4af27cbd33c7c93e67a1546535316f9e56b3714d29acb58824e72855c94d0facb64824ab1266b74db3cc90b745a4a2cdbecb10a33deab94e85987c9bc97b5b2c157397ab255a166678dc13dabc6d3b6598d6a07547ce445e7299adc9996acb2a64deb22cca7a7c6c67c959a2664cd3610a3a8f34556a5c4db3c9aa729bacd7af1)
(k 9 13 0xb30d34b967175092317b4134c669a6a1928a133c37e5a2ae82cb34c2bcab2ce82c97a891284558972cc69a944ad4aab8bd058a2469ba84505962a58aab98bf4989319ba468b8df0b5a4ab4568a7ce5466fb146698a4dd6b2570867867b2d6b371379c8612a56a32c5bb552f2d2728d925679ab230b38d85050b29658af6ab25ea16b370cf32e6e28cb7097358facb272b3a7bd47a8df5354a46c52d356a136b76acc5e30b0df0b352b2d563f542294b55c8df3f58a2e40bd4bd25fac59684ad8afd0c550c95a7091e269a6e16a2cd571b23e33c5aace36f1042bb55a166df5e9aa4fd6b370fa2e5da1bebd4285caac6faf5aa1365c98d3f5ac8e7a3b414e6faad92504ae953230fad35cb5426cfa37c69aa572b5988ad33cbd0eb5ed0416e9b9fc8c6a9562cc9b9b8890a7448aeaf5373f91ad448d6a32d5af11661aa38ad433e7658e46bd4d9231aaa2bad5ad3928a727c5cad422572ab4b43852e324b54f8e155cdc4263e938979db4c9e93d5a8852dca32468227d312c69fcf5be92c8d8b11)))
(br 100
(br 134
(k 9 13 0x27c6592a12a34ce34494daaab13a4a98a25d313e5aaa713222ec14a91713e979c69962acc5a873598b322ec57e8cf25cf912ab11273f92e2458ab31533e50e0e2874bad5964bc2853a5ecd44b93e26b274bd1759a5432d0e4bad58218aa71f28fa2eab6fc24356624b839a64fd1328bb2c9892e94848a5d318bb555614e3c5274f9eccf1276aa5d620ab6792ecb5a8589e34d16acf0f165a5e539294bc39c2cf619eadcbda697568cb47c4cc6c0ff5393ca48dc2c23e125396a25d332f1fa0e64bcbd3210b48a5d9656c5d66f516a58899a867b12f50a4d5a23cd52d4ab867c9cf6ad4f8d545d2f0d593a2e97a5c46c94d2cfb112b56acc40c71bafbe54e07b46e6a948912c65e0f547ac62efd1f625e2e5aab566cd26a6a9ea26b453d55a222531fa6fa227311156849c44f19a96a7ad35122167b0d58ba3c85a2edf0e6cb4b9352f41ec8b9ce8aad09765ad49da9ed5608284df8da4e73236930ad2a8ad3a8cb5a8a1142ad6accdf2425351113e9134526a3ec85c5e8aad1fa45d5acd2522661646e2ef515a25d8265ad566af)
(k 9 14 0x3544a4cd1be6683ad14a570cb55a98c2c3366a9699ef90b34d57a11e85ab42855e53b7d9b190cb3e92a274ab56870cd47095f45059d155e0f697cd5c3191d613b352d4978f69570cf57a49d2d2474528aa1bac9183e87d5a8d38bab5d73d0fa75cc5aa167354b47d96a1ec8f5384f89723e7a514b5562f44bab42447fa58e623d2f3d16b2d59b858b1112714a97658b3222609246f9833b1666fc657a14e57b7d9a1314eb2cdf09d2ae9e71c442c2b3659be1c6b388cb414a7caac9794b8bacd9629dbe1be58d4b47a9c43a2eab08bd2d1e399c6b388cf58b091aa11a6aabc59b3542294cd568a562849e6aaf334949454d4679f2cda4ab4668c156cf45994ac58d8a289ecd448ec34556abe220a0a94b38b92d25f3d88b16122450916684a14539425997a284b384850c8c8ba46ad0b33295abd57857966a12c59b4519655933479270f68dd164646c84a3e5e1674f0a77d9423eca759c9e52a58cbf44d56628491a9c9e8a7a7ace5212ed508f579455988f55d0424621696b3a0891a9c91a85aa15f430cf418971fd674f58ca62e23c53a848dacc538a759cbc22ca09f542598812ad4f2314d588b12ce8a166cb5583992f59d2d3347c5e322cc1cd5e59c6c117479cdc22ccaf7891b22e70a3e322cc53d66af94ab41d691a8652d522eae9312cc8f8ca522b4b511739acc59abe5acb85825d0225d1e39acc3e91e2bca0aad4262852d4394c9c47941a1c5d66fd1c649d1755897122a557894cbc39a86a5c5c5594b94c9d66127a69f43e91efd58b2e12f5))
(br 149
(k 9 16 0x2de5af950529050582a13164e7a848d0662ab094b05c25a8c126adf10a57957255e85892f70ab4df6681cccf70972ad7687a847ac59a5ecbc52a6223cb72f59aed0a5989ea2c425d633107d58a859b297ec6433d5a6092514a70972ad30455b55da2b42bd9b2519ad578855b0415725316828ca9452519468fb465621f655942a524a3eda22354345a08a16aabc6a9196598af5252355f61cd2935646cd7ec5c304b52f64a28aad669371c25159b231c266cb5f20e196af44b55a4a596cd0a2ab55ed5788c12d48cadc5a93e4656ecd182e116eb976892cdc569aa4a56f230e1569965b8a16acb412ecf5684a4b6831cd6e184ed1625acc5971915a48c7b6a85795b2965bc5eb0b05b997458ba5e32e6a928b918265b8c2f4f56f9177eaae820b9cee4ab7062aaca9ad532284b52e5da2bc33506b50c5b0a5c54e96398c5b0a4aab528cd19ab57cb2c4192e3e4a52f556df14a5b98a3157afd968e112d4951ebd0ab5e96aed050b2cdf76ae4a0a6b451da4d65e7ed4ce38c855b046299adf18a113615e99e5658229d3f94c9430652fd7d8bd314948bd47c940e69f2ad8a157255e8a176b041366291ea55e833a5c9f23cab60bf5a709)
(br 156
(br 134
(k 9 14 0x514c50ea6f916d50cb578c5495d6f92a7290b9305aa356162bc917c9251f2608c175b54f594a846784cbd5963ad8a445725e86ac5d221ea598d53d55a62a64df0b3a5c5d2e33cb33e4929be25ceb8bb542b59e668af2dcf93adab2950cb47595e5c845dd6c10cf758e322e8f66ac66a19e45d825ca5445e8aad8887aae5da042d22df888972462f455ec645998a1564a546d5608c14d856a5cb315a123174ab055e19e599d4a71663b442a358262889146c16aa45720cf9aac44bd1753b559afb0b77a82b4b193a443e52a56abcf5659115c811ecf2cd63351162dcad4c8afc6d4ef96692712a3351e56a5c25e2e56acc26d72cf5ebc45195a598bd444d5629173b4252a36abed821aac14d92518256ccc6095a14e536a9471775829daac57a8bd15a7aca41dc69568ad23d1a23cea3ec46c5d0a62c4423ca32351229d2914e51c5dd626cab60b5572d3)
(k 9 13 0x37d665892f56b859a32ccd0a34aae5da057d14cd589453357b2319aed7ec6415acd355e22ccb92348ca4ab1172d57688cb3ca0962b31567d8d1918fb28668c8e8a6aabc4648d284d5918ad2ccd57db35fb171825e8af2cca2ab59a2622dcaf50b54919c2c5246cd7c848d5a98b54989358c832d5f3568b35e234498a5c688cd92bec7099a2548d5cc65da16e5998a2873f16ed146c8c9482659b2916ed19192916ed196a84132b7688d18d8b72ce52f1141469c2334b976c65eb0b122166df5c88fa2e37ca770c666a17b1912a9b0bd8c83a92aa2a5da2af7e826e622f5c22345989f67aad729527a17b2356848e7a98aacfb5c891a34752bc539f6b968d15da246ad17a2f52a2f55aeb0559be76a6d821f6c14acc414f172f67a47c59c6fc7e473d06fcf4ed9184da465b31559317d91f4c491a2e48c8bbad4f3d69ae5aa25a9725ad315645ca7699f6b92460a72ad1b3d7d84bb7cfb96b858b11))
(br 86
(br 177
(k 8 13 0x1a3378dbe4918f18b85254550c8cfb85c94928a2becf185c846a8c19a89ac9da616b1b9b92549ca1832d2266cd63612750d664b377c859af446d9af9788cf0e6fb34c78c2c788b926da72f90c3418aaecee1a24f0da69431da48cb968cdc9ba5f0da286598a3856b3734c70bee6a4ec5a9e31b1a678cbc3ed2aa296a6a98b239e852d275a8cb78abc59a4648d2f69bac1ccca558b313eab5a9e2e192c447a842e7e97d35623f5255157a25e92a9b273d5da28a8bc943368a92c2dc21d67096b3d24e3867f250eb92d16221a26faf4f508bbed7ae111e5988bb061aeb16270b366b19)
(k 9 15 0x99a4e90c3475a4f110f52872585850ca5fa50c6a95670c945a82adab3f75cf45863e22e6522e68a34b518a8b12e3451ae39e95f0fa598d5a1d764b4588c8c948e142e4229a30687274861a0c59aa4ae105796cd325e919ccea48d162be4b4588bec92a164f525888bd25e93d345154393c4466be61af10f53865e26b5319e4367b4f8d8add353d9395324e196ed2c5ea70d24768b95e9c285a6a25caeb3d6994d3e66085a4ca370a4eed09370cd4146a6b85f7253f485bd67e1bf3346c5893354df7291292f5fb230e1469631711b499a60d139c7ea63ed2591c468b192463f62e0bd708e17c9177acb4335e219ea129ef17aca4384b9a1c861626adf1c293d347091b7ac2c0a12cd4b273d652fd8c9271eb210b53c66e4ce32908eb2f65b0b11942dda52545588d34b5ab1724e8d85ac6e6e1ab170f32769866a849196834e968dbd4eb8ccd42d4f1659d63ac78b363619a48cdcf1939273ac913365af926ea78f99d87dbf47cb7c969f74319a7cb564e0f74325a69acc9da86cf7aca61a1db454b496b14698ee4b49928aed4b94f0d4649a92324d6a6a8954d44bb5459926b5938d11824b87959ad459bc44b9661d47b2767360bec3da7a0f6fb68c8e8aaf027686b59688fad5aa1ab174645163e93a3249e5ab516a0eeb5938d58bb4e1aeb1f63ed6a5949ead47d94391d15da3ad2724e951e27d8a73ec8b2147569d141a68d28869a34e213ecf3a877136439264f28a85348d33cad61a1a62d65aeb6aae4514a296b3d465da25c7b27eb5968b524648e8a1c639a364248e973d1f72d62b862371))
(br 79
(k 9 15 0x62aaca48ed4d5239886299a8938c66b4682a10f598868bb6421ea8dad4fb92c2ca1a5e0c555d04d31fafb938ab0e162bec23e5ed392c24608c14a89d1f495988d36885acf44f56ab90fb5cb45da09b6096b311be7d8225573176829cdf91aac234811f646b59eae5aa2acd33545986ab4d36274cf4a89bcf46aa6cfa275a2b592893c24559f62ac549beb59eae49293d5a9257db858b110df4192537ced3e431532769bf11106d50df137259a8c1768c17ca847689b9a89b7ca22b59b9091472126b277d8b924a2cc8f264f98db35e2060cd51151c9c849ea305372f69c34979fa49e223f4ed688eb26a88c34a09274a8a152bf58221c6fcd49a8df46d0eed0df3f646938b73f48f2ce5f4d0df85b859b191a25586899b315081a2b566c6c669726285abe5a32d18b2104cb465a3449bcc636f585862d0c6f8ab3edfb271db1f848769355359b1b37c4c4cd3d646fd8c88f8f11aad3938c11825ac6e76f913734c3d946b5b54fd182df93833cb3508a138cb35ab34c18dcd43d5193c4abad466cde370b868c12e45ca5493a32688c14abf46888d5c87da46b93a919428b94abb44b4fb5cb5426e1a33d2a2623ac9b86d5d7268ad429da64b6123ecb55c93d11f2d70b162371)
(k 8 13 0x167351ea50662ab1662ce63231230b791bd6630b060967497ec5c3f5a634c9abee4f09091bb68a51535628a2b5425556699f6fd05ba6c892e68a304b72e5aa2ad2aed988d528246af4c53c4a09e31b0bd2e5da0fab71f6bd15629cdf46ae5aa3ed4114e5196e8d62c8e7b11065be4157316a8a2b05f2a18d8ed37e2225e44547271fa519451673560851cc5ab176982cdbe2cdfa6acd435663177d8889f2cb09aace3665b349393645d66bd78c346f8fb70855966df84821d83111454d51760996b11119ea8a4266abd86886b2dea3846f8b165cd59a5046f8b333597352ca9e8bd9a9c497866ace6a32d1b2de828527a98c45da262ed28b111316596e2547d89523e2ea560845d4a76acd9a2948ba474528a955ed05fb19)))))))))
(br 147
(br 132
(br 170
(br 96
(k 9 14 0x1fe94a5425d2a4a5064d1197f9c627d728d0e757843b4ce75192932cd129a79b8d2e7d26a2ccab12ab10e94ea7e9a0b1a69f47f9720972fc9271d352a8d8a8e30956483facdc21ce7308d39a5dc73b081235a20ce8d5cc444e8752357228495235c7351561fc97318a113e953995333d1f38d46ff96ad415671c3c1cd334fafe6a1c61a53b21cab5fcd51a4a45bc6d69871a357f35ae8992342adc33b1561a5327084fcec4fbcc79aad1b350a32753225d4b299e85c676e11c613a69266ca2e4e32acea172951c6d146c44b888dbcaaf3516f5c6865844bd0ea72996b14648c9a68c916625cbf4ab8676196972442cdc283324378c92b8b328cf62fd62959490f324438b34f96f38d062cd92b525a950734f88d2c52a234b11a53abf9ac341f5622859234622344a19a8e72047397e4d54150a645357e4bac52a12e2657e55c458a4453513555946d129a2ae822bcbf9aa841fc971ce5f9cd760e7719cd4639cbf3ed5e9546bf425d6a55851a7c3cd770f1461d53ee703aa7d02488733cc4394ca19e67746aad721e6652d436a949a9d494a834f12e4f839cd452d05572b5084b9f4286ab5ca1a8d0ca5aa84266878793e4193b39a757eed)
(br 89
(k 9 15 0x3f48f9c6748c97e8bf38c6687f0ca9786b2cdf70cec38dc238d6216a41a04a11427b19ae112a3db2438dfa7a91b2e4e366ac69a0999eb14368faf516264bf471b3682f310d2adbe2764a7e8b97985321ae932cf3b78d31fa8689110aa18db25ea37c9d1bf0d2ca3f59258c6d7e0e26f8c5799faab162b9038a55c30d0874ca8248842b24d32fccd58c6e7a3f490a821ed4270bcdc735042b25ea6299a1223a864d852b0d12d43b1487b34275562144b9f592f56584e98a669bc7d956576f83852a1433f9ed42cd0c9989c226682c50b164956f579ca4274fa2c4815c8cb1c68ca8d421424bb342ac976591979ad448b14e2232a51c6cd17ea116ae19290f39c48b4cc517e9d748c517e9d7e873d0c2e502488d32ad633d2823f4cb37e7679c644b8812c48d9e6a1379cee309d588a1398d23f522bf42c747e92512a5ccb419471929734f2fd6a143b28eb2d0e11d4872656a6492d55a534f15627d3abf17e28c994bb8d8b11)
(br 103
(k 7 11 0x236a121a7a8e250b2c3a466c6c205da528ff66bcd42bb0f34b91d5184ba9c41956cb648e969ac434e36475460e33b3d5257988ea8c8d9fef3688a313251c6c4d51d8d9fef3508ab135a9a3aa326a1a5e6346224363a9765ad4508cb5a95614ef323ae9445a6b911a5a93a4cece13e4cad439a669d9291b266cb509111a71b3a420c8e9cd3a24c835ab2e76bf)
(br 82
(k 8 14 0x1414a434d7268d34474b15c8cd508b539cd368a144a98a2ed42990c5345c634473a66768ec941a67d5d8f564814d3ebb38492ac52a07b57b3457956c910a4a4ff13350d2ee33daed4210a43b4d721a64ca844fb858a0d3a6a7ca711d2499a929c6a3066cd46993e53d356a8568bcc578a764870a74fb628c943d7643cfb5c8a1324d12e556df03fd1b50c74508a18dbb5762750f34d8a21e73aecd35cba410f39ad45aa8c87a4a51aacee3eca30a6a4b5339946ab438a34f855bd47d956d13a43fdf655a5479992879f67d0e643a855e25254ce67987d1249971abc558e9284d1a9935504689431d15dc6b53152ecb)
(k 9 15 0xa13ec830993f90eb5196668e95a9729f0e350532324992c44ea7e9a94afc2fd3219ab16f8c579a9c315e62fd3205aa4c91b2a8227487a99cc3258a768e324c995a9fd963b5beab10e20cc92766717e64a646497e5cb7d4e1731b3ccdf55888a3b4344ce31925f8bf4c8bf6fa4cf357cfc0fe1929d4fb2c538fb5193ecd588ed5c81f542f512950bb479932cd3143fd32798cd3b652955d8870c57fa6476ca57e2e45c98a37ccd64a9c7a8f550873a859a39cf35cabc1c6f31bee15084c9e6cd648e373aec3f5c6bf9f84eb2c7a99666a842855e27c4eabd9623671a9c3ba327a9c6a166ac4648b10e240b352a12a42bf43abb4398faf50794a9194291b7a895215c6cd50aec4691b434e358885508ed1630d4aafc2848d7a84cd2abf768a11e665c3cfb66ae69a7b086a5425556cb095559febf58894a548d0889d5565fbb57239cf3264af2e47d9ceb1668234994fb4c222ff4fafc4ca3a23af34451aab628749e6a714e749961f4a779a4ca0a22748c5282b979a7c408e17191d68a8c5fa645393e32d5627ccb2fd321112c52aaf18a5c92aab18a5ca7c505a6a7799b56b151da5a9a24740e69d4b5326714e7b628559767153d0d16229d92435763fd7e2658a7b17e2c5a2628bf24d3e3999dfa214951fe4293abf0ceb5132c57488138c245fa66aec2547d0fad188ad47e8ab38e22c551850abc7ab243d4ed0b1204cacd508ff3b4719a2cd4aaec6499a3fd425383490a5050258a542c59aa17187fb342c8e335444a6c75a2b5798fd13eed1424a8c94e89da3a9d19353398194b615ce6324867aa75e613a5092a81265c6af0714e8c94a89962aac9a8f37686910664d4e2226476aac508b23ea0682142348fa93204ab8ead59697)))))
(br 135
(k 9 16 0xc13346887d8cbf4599be2bcb365c347e8ed1622ecbf5094950566fd8c9a238cab19a7eace7a0a1438a13ed341ed665fbf447566df27694b2e1a851e674a222bd8212979cf46f9974d6693d1765cba5da4c42c6533d26238e334d7e85995f2907b5f8531767b3ed34cb37e1a951f2608bd32c5e9c63b572f30ab0c146932e350bf69211ad130455bec608e3668957eace7a156951821cd661cc8727d7e9d12a4e8c1558f337d72bd13a5c8cb71b366210e8312a532a62fed67b0bf419a6599c75717e44895608bf2cc4ab04a62545da84a9acc589424f90ebf3dbf44b98258d4b5994d999c6cb1f224cbb98889aa67f2ed8252d5359b7e1b351a2768e3475964c455cf5be4645c9c7490e3a6cc44e9565c9c73d798832749eae4a99731d74929262ab1562ed06a125255b2c74a622ae329eacc28582285765983e942af1429765b8dfaa5071d265a9a8e39e9358689d2acb90c62ccaf34ca70d38e9a4c622276a6a225ccb44f5daac853a6c35d22acb91628ec34e36593d2ac113494669a9eae4a48b39e933a6b8de6b50977196609f4196655cb42ae529ac344b93e2656655cf5822fc52926bb27cb36f89ad3c2972938e6b311c7490f94293210eb327c43aad833d798599731d748f914a559c71d1667ca7a4f6632926216699295c64c53d55d05fa12f2d1c7351419694f52e6b3188b141e6cb4494b598c1297114758a1768929447d56c126ab3a980ea4ca85662fd821ec57b066735868658bb2ccf679d955717e558349fd676318259d4dc725)
(br 100
(k 9 15 0xb33892361384c1161489c22cd82bd1662cd021e6b3a08b370b343052a658444993066a955e91b3cc4d54edf66cc44a8508bb0fa9359a15fa3cccd4743e942fd528799972d4756b1916665897966bb0fe599294bb2c7cb7c4b93e276634a56613e555db052a2844a9c44ab2c50bf4334957085fd2e62990bf2853a0555fd2d2d4ab066a2cc0ae719cc7f25d66c10ee54d0e24cb338cfe5792ecb5ac34304a74e85a8b35e94a93264989829d3284cb34434869c69959ad4e216ae1304132b329d7a29cbf7cc6c4cc34589825794e5fa744e94ae33e85d956f9156a50cf46c855d87b5790d3fb34558735f95e9d5083faf4a697a4c4f366aec559763cd6af9294558bd232cd8da1a39dc6b307f1cd661cc39c353e2764f9ccbd5db052b250b39e858a5458acca1a6821ca7a5c6c24d7e0fa971cd672f4c8814343ea1abf0832ad4a4b94d4d5293da84488f62853227c489427342acdfa0a53f92ebb1f24baac29b2914da0b8cfaa711b38d76578f955a8412acd1f6caa696196885a594b8d85a93242a5dc61fd56b379833d56122cf599cc5589129695599fc2456652abc215662d61a1c5562d5c69765bd49aa4a07397a6452bce7a1323f4cb2ce522529998c34274bd2fe6217198a661b3517a25499868f92955629c55be4a54ec944351b9a8d33ccb3949f33da5965435350f9868599f33bb0c941ed4e558a72ad4a27694b2cf30e72f599f33d7d89f2ac5d9ec3f4995d956a5073b09611ee2213e509ec4f99dfa12a38aad96972c225e9913248b2e1a0fecb559c6b3968fd0fd265663f5f33d0a5244ae9f2a17e895a943cdc6b3968cb2943697abb9c6b33e67b611225092d8887359ca126ae34ccc682c5)
(br 121
(br 125
(k 7 10 0x5aa7da34d1f2a6cf49ea4a4b52597868a94b517b25a6d84509153f5962d5a22249ea54d15e8e15058aab1424c4c111268cd57a26aaf1414acf4d16684eec2a54d43854b3d6288914acb14d9e860d3632953162aff1615e99a14a46d840d6cf19a684f95e5394f49a345794ebd9aae429457ac44f52ac17e8969fb6104eb8566528a32aca77ccf58b29)
(k 9 16 0x2c2689eb4d1d22e4449a31ba4cd4ac8b3a68bd535562c268d35358dc943155645ec229c70b147d1c2b38d853d9ca18facd1c2c57fcf45c8a138c469dab9a48bd3b5d221c9f234133152c2976688da6b8dea314893045c92a608af28d122254e46d674b1c683058a55c6979e8b5254b91c67c8e365bd44c5da7aa848e85093221d1a7f7188d3f5f2c555d04418c513e830d257acec22833d7f8a3282a1accaf7189f0e3a1aeca1abc71acc7fa534b0a35a92938d664a446b8d766f09f1cca35a8f559a0d4217a70cf43d566254a13456a2557b610f5a18b39eca42f67a304b550bfc3856625450a957612a509a2a56093d16f50d25435ab8d2e12e4c57629b255ea544e8974a94a5e8f912f435ab440fe3ba9576658ed29582a114a608bb4f8a34384cc54b30694e91ac11a246a3aa53fb15572d14a3a56a16af54c45acf45897b254a89ead4bd6893b5c88ed3c8e97b4908d608a7528ab7ccf58a494a6bd4a7a571d262a4bb5421f4b924a172e91f67ab514a469425a8a6a85723ebd49a87cc5529ae88d4a4f99eb14688a35c98abd0e95a9314a898c6d2950bb6962845caf4748e99ead423572f513e9d94211aab7cb16822d498a4abb17a5ab447a9825aa84a4a7a9487721d56c596b4c5965e8e81f4b3b2af44b56a2cd7ae11315cbb6961652cd7a76cec1727db2cbc67963529671da48fd254b53d417a46ae6ce71c56822c4bd2d428caf5e9822ecc15a8a52f4c10fa812c5a6953445eacc7e9ea76a843044a86b50aed4a0835195e9513b41a9d7a3a468ace7d2856aff0a59885ea5d663d4a550aac3456a284b5768d32cc2d8ea7d8a8d32cca0a85eab90b13d4b4ad4a54b86f1a25daac5a94a97b1b8e9b19))
(br 142
(k 8 11 0x13d27a314a4a850b1b1432524b1118a2e54ae91662d57e445724948dd25423f52517ae94443f4e9a4a4aa1b4b9c295967e850bf4a1c458a2e425d4acb37c5a98b1113a5098afd688c574cb44550a214b5314a565855b15fa0bf2ad66850a53155624ca525d6acb172294b955b7e7a2f469a9452972c574d045e9966f8b1285fa1564bb2c2c8fa39cab59942fd1fee952859468de69b53141a6b2d6a2f2b52a6ab16a52b8e4b19)
(br 149
(k 8 15 0xe9495114f42ae4abd1fa769113e62a928a19a888c55254f465818aab27cfe1428526576738dcd56a4953509f29ddb1b69d2c7ea4a9a9357fbec709db190a114a2ecab27d82c5708749fa6fa362e50ce17f8344bba18e392b0455895285765fbf4df7c8748e9509a2fd9a89515e5fa74578df55af44a9a27495365ad42d55e558b54fae44b8b94f8c1264cb55b16232d0df668c13a45a94acb37e5a2f4609f2156c10bba1a65c6c5097659becd9e8df3a4748ab60ae4286cb1b76812aab989d250cd455a3232cdf264ab50d942fca17f9c638c3f92ea51cd56c57e83e556df3f5eb41)
(br 93
(br 150
(k 8 15 0x6fd3d3b29a97a4a536624952fa485c8976294225d672f0b333d42419562cdce18a912952ea337ec3530a37e9be434b9978b9316235b2de2236fb082652f3b1da3d4a594a847ea22e3b486fae4559c6c54944bb44315c30db2d0c5292a0952ccc5a9a96a37e8a99c731888c5294c10bd4a96a62c468612a43532bf095a9895a1aadbf7112e436b62e50d5982fcc641a64c11da294ab60ae47ca5f0d0972aca560b8e8628492a32b30774a8ed5098aab0e19792f9a87aa84957cc344653d41bfc76a2252ae44a84ba54b54089718a775294d3f51146b8d460f950c345291ab911a5e92a52aadbf63)
(k 9 16 0x5e9db311ff3d315251da25c9f8690da690d92b048690d76ba492c449d931526a64f525a7c6c97858b04df2648d9bef50ff5887346bf4468ab265f21cd1b37dc2c50c186972ed5f92528697a64a1a5ee90993f8429fd6610a4cacce71b0f54c69a5266a334bd928f92b74d163358688dcd67aa35a888cc474c348a9da4d61a7ac6c2c4ed10d58bd50a3f47cc352a1bf0d1327cbf58a3f4df46d1146afc76a6a1630d74898d35358dad6e34b088d966214b317e8598bfa5cc5498a8224e3b4d4c948ee3f4cd2f5125fd2c6083aa85fa2f5d3499a8972245ed845e9dc508b525d665fa6454c4a97ea9a666238c859ac6c4ec4a9434394a622c4a19abf48a8b19aba61a17e59a64b0885266c6112b5334e31b16238cb352bf47e9da5eb0429676e99e89521a3ead44ecfa7ea94cd14359af64ae711a183153b4fda48584bf38d1a5e871a659b150df4aa2260bb4fd98852bf45cbb5d22225e99b3111a5e9c666c5438d324c556fd628b1ae471a54bd14a4abf425e8dced4b599bec50954c87c8f955b15fa6f9d25b22a28c993f4d32ad2a236993a4ab628ff26418a994489959c6ce95a9067a2e48f94228686ab052b14a155bf5eb4122e4341662cccebd296cafd11ba48dfadcf42f5c3259d8fd0c13eaf48aa4a4561ae1236284853a61a5cbb65e10b1b11542b7cc13a4fda095346d170a3668bd609d212e41942a57ebfc294a620cce295d23f5823044fa163624cb36fcec25c9eacd5bb1cbe9b19))
(k 9 16 0x1f29a9fc3e5be8325e730c1444e99a8e99e8c13a61ad321a38d498a8b317f0d9ab9c9d8e90b386bf66afb1827e9c225ea3304df3f57a196b976c642ac55b044aaf44c52abf7e8ab0cb305573d464b9768b93e4e38a931454fd4f58a0e35fbf455b2deb411662cc59b15322e4b3748ab1662ce5e97608c12e4bf13a5c8fd71accce10e3f92eb312e3faac2cca54bcbd96434ab2e45ca4c6594259b3c3e541608c588b8d472d19616acd314c10c555b2d062d4559f6cb5983a65a9d08cb85670d18a7aaad2e0e95a972930bf8d9721d27ea4aa6a6afb1ea5fcb53ab3338b9173190b90e19ac3566fb09d598ed609a2ab6f846da2b52e4385119684d294fda09f6c50fb2d4e716a739067a2d4559ceb921a7ea84969f6c53b94138632464e73ecdf46da2c10e1142ed608b51c2c53b4e93f4ce2ce36bf39886ba4434e6c10c57f99da61c47d344528a568899bf50d4ab047092e609532ad1b68ad47da5a3447727a86a5c3a89d70b056a4b54156d56c50fb2d4fe34d9eb31f6a08a5095204756096652ad69a55ae5463fc52e63111494661b3b10d10d3b9a2b52624ce1abfa584a96b0d7da334d1ea305a21724652b4d7f85fb04cb4645297e7a9a3439d868ad54b16a5c9a262d0e232d12a629198a8c57e9ea2d47e91966a54659faf51d2156f97eb14b741062915c297f4b988c532c7fba468bf51ba48fb12e609dc73a24f50fd3a4c1398e9305a6bf86cd6e29f))))))))
(br 134
(br 87
(br 61
(k 9 18 0xcd2f428487a468d2b92ead17225d5a0c69721d42d50b17e9aa7ca3a4b545888f94450e515234457a2fcb1a687e9d4649faf51224b942d59492317b1d08d284c9909f34d0bd4b8f5076d52c54329999f45e9122669f24d5a3c4e734cc94e866a1c4cdf27d50c943367224656e6a324b09d6529d6598228ac91626693356d925ecd464ca5fa1f3331f294d2c509c33556bec488a14693e08d5ca44919f664a747d8c991a84ae27446ae44d5f691a84bf43b7c4692e5f8bf1ce790ea439c28d5c8d339c9cc3cf91ce9c8adb4ce715b3ac8e8b1129a91c847d97e4b91ac112e46b855a4943a9ea6ad347d9ce1d4f5356474315a6a93a3acd4699f6738c12b6474550bb432d1a48d332b59248cc1335425f8c913e569932315a5e99a64bed0f266bf43864976bf1234cdaa7aa845d84f49ab52e48ca7ab63564635687610d5648fe5dd2dce99088af4d59197e2fc7d9e2cd568a9c657644535354929ab211aa2856635436bd419a4a55a6d548d9fa6fa22334a11568a46cdf9a9ea6ac8d92a7)
(br 101
(k 7 12 0x950da993b8b5324fe4399418c8b9da4338cee43a444a87f4c8875692211a3cc8d3f15057409321d47db84994f856a84569aac915a64ad4fb43acc27d5a2656a204991429f2c52a38c45e66718fe4cce34394c9192343891324fe7198c9aa227089accd927315aa346b049d9353c8eda9a46474d51024fbecb50e62d4d53d4d6995988711a4090e660ad94a6a9926a8ead5c697)
(br 111
(k 7 11 0x2ac3268b110bb888e1464f18ed343c66a264912b65315081264e63ecbf4991d0f3354facc4c93545d1a2449a94b8ba34993b864922bf4393ec12ee2d4a11768d324ab1f6932b85a97ead126c9438c12d460ab499a84a5acd3ef908d569921cd3e4743ca7cd62aa3ca7c43846af4e6ad0a2a84e6c9ad8912854d0a16a86b5fd86660f9568f964a1d4f23)
(k 9 15 0x264e9122d5126ad13739cd62b45d9ce993982bc3d3749a2438cfe3249f39b0429d7a39d762cd921625eaedd22442252659b24469620952da4dcebb4c86b4548e92229d92970ea0b69964acdaa284b31c6ab0b559b244c9565887746aed82192991224fb54ad0bf748bf4c9aa16a78a4d5b1517617ae91ce5da64d63ec445fb3749a247f4319a2cd9243c8793ecd17e1f295224b373aec44966c94c82ed631513a5a932b374864a64138ae8d0f94c85da245dbe51a771a69f13b59864ace868714d648fb2d4bb0fa384613aafca1b25663b5351cf298a8bf2d4889e2c97ca4d5a123354ed15122f9276b31324a93e156b9325228a8b527c952429959d0daa1aa91112176bf324fa990c92ed7e24439a7cbb5c89f56a343c89921d7e2c56a0e6ad27c4ca2ebb46a55825309f245aa568c94c84a922d52645a94e71ab4da3a445d22d514e2ed7e9912278ab62a324e91a64388ba348739873c5d4d49ab44d57e9ba96738c991a651229c48942d50e75da642ee9e928398c6f12856a76ab5f21264397a6a992a709f24c8756ad46a89527c70a4c70a1d5b251265393e122bf3250e990d3568f18e8a16ac5d66264f90913ec8c5597e1f593250bb5f859b5592326471715650bb418d1a6485c9cd2329691acd3eb560c6c5693e27ca713eb91da468916a8f15eab62a444b51c28eb351210ea129c15a635ab35f239c509222d55a8709aa1d6a9f59846840ae56a9f0b54f88746ab582a3))))
(br 105
(k 9 17 0x1065d9224fa9ccf0ee5393e172cf3ad260facf13e53bad06ad17208358ad5d60fab12e59ee9048ac5065d9561dc834fb042b4bf1aa2aa9356a9c20c2b6226a9cd6a9f758e912629d06ad67850922ab0e6419229f60d5c3a4d55f8bf1115cb3d5a2c4b3324bb1822c6522cd7a9105e99e6324cd21bd2903b37af52224ce62349333c498e6bd3eab52e4f8d5113569f42159e5d842a4d5ab90a13e6523e6769153cbc438ad5d8d559877172870872e51a48b045c92a2e522d5034a248f9763b6b68d254eead558d51d26a88d2c55aeb1760b13c4de8d56ae48708d2c55a1728d2c5d21bceb4ecf96aa454e1aa2767321d82ff2aa6abd4748ab2fcc56a93b60a453e530172858e91f569767755891166c9438b92c4b52ec4896ad50b93a9225da148a9d667ab5262ccbb23b250b3758a13e4ad7aad45095aed4f84fa74b52ec4e92a910da224872d8449d6a13e522d504b758fa5c8f51f4874f9551396a9daa13e5223b5113e576851d616c6324cfa234935c922ad53c6c25cb912ebf5883e8f576aec3552e43afd4218abb1aa508cf4aac53e355253ed660912e4ee2859ebb19eb30eebf079288c53a8790dd9e9f0fa515da0f197a227d3aa5d5a7b0bd30421d6aa116a8eb1422582678b130467c44faad7f8a9ab7390b35aa7c54c53cf56a2858b1d0cf92824e226a9dd6a53ab5d608753b14102eb142cf8e9397cad5ea17c354bead10eb322276911142ed3e68a142ed9a8f94a8a16ab049497a6a93324e2e182d57d88ba228d3554ec54884cd230b5449d7393b888d6d0e7503ab544a673331626ac5cee273292f51109c94e66225f6d5438b1142d553a4444449b54adaf421646b10b5ad9d4ee44444b544890ab153ab572a3)
(br 96
(k 9 17 0x1929d0736fa1e37c4e9cd92a11be196cf09d299be65ccc96925aab8ce6ad0eb4c8e333d5a384913ad62830e14195a5f8ad2442d55a649cd0e3242c62e6f8b17da44feb310e47ccf4192507721d1ab5568275c25c9bc32421ab64606570a7506876f8cb1aa1beeb4e96411acb13a46b7dc2831c670b24fe11ae105a9a4f92767cb853a56d1f196384f98db3d1aad324e61cc469f248daa21f538f84a539418be50df2ad0ed428e6a12ccaedf0ca6f888b7ced1be3eced32d145f9962cca12fdbf354e97a3b50a37cb92fce36a9fd22ab16617e7b17f2521838506574cc2ad663e55a284791da6aaad7213556aac56b250f7090dbe1220ab6a8d57690c5a94d73231c28305ab55724890e18a4abedc2b33f8eb16ac50ff244ee8ca8431522255c2b3222768ab3edaa14cab26ab59e874ad4ab3b888b5632b92667d8df758ed5c8fb1fe3dd55c2ad12567a661ace11fe4d5c3333b93346d0ebf39a7c5983eb54b5648cf0b559b2459a465e244b1048afe667190f38dc21f59ead2f4f645cfb264ed1661dc469cc7b56b85969721e2347b5f83bc3cc90911f562bf4a81fcfa4a966bf4c8ed3241da63a59068d07f3ea65423b462a64758ed708ed5c8b96fa3471858c5d7e107536fa455621464899878735fa543865a3861ec54f8ed1ec2ce5e3db84899662f4f67d4baec48eaa33ce31c6957083b912c52542556aeb12a3ed8ae11c23155621c815aae53e11f888691f5f2b529a94bec3e64a4e446c44f95abac76ae413a872255627c87092719bd1a05f46b1471a552ee1568eb1f462b84b9070a5cfb195d8ab232558f9354ed50a1c3e5f63b4d5509dc0bd2665e2197c21daaa1ad84a6325f3e46aa866645c8bc657671a5d22a3)
(br 78
(br 81
(k 7 13 0x4a942cf2ccb90cd918bd758669bce7598bd2d4b1678bd1f2f51f23ee6a94b3672831725994228475ad4ee3accf0eb3b9d4a989eb3cfa66a0de23b4b51665c93da69d26f17a7719a3e8bd2ca9e4673c742e50e162b91d6bd3b8c553a4439d9a3e4ab1f2b13b94e2247b3ac2858af943848cfa43a84889f2b567ab459859bc4b56789926a8ec94e7668ab1f211a28be5c2fb2d58a9f)
(k 9 16 0x98afc315563e57e5994c384cd56972599ec2acee48d3ecb0b52e53e09f2231d91b14bd091b8c91b14f6c95389117a46d8a850e162a655611267a147a8f948a657e236853f4e9598708c9279fe3dcc4589637d8bf7696b231725a9561926320d7ecf05c922b109fb0b85f65aacd967f09b8e164ab59e224cf1926294c6295b1b15367b2d560e164ab47e9325a8fd56b1474ae53e33c27c8367a144392f46e464bc5ac6df248d1167ab4648b191c76a1d9ecb5f82d4fb658b55e9fc7896acf2fc7d96a7399e5fa7d667321e2fca717e9f13e998d8bd2d420d4e2449f4cafe2214ebd21e4f92510629a9e3abf7484c9c243aac9f1e2a71115ab3c298ee2c44c96253418873193339afd5aeb0419e264b84b51e28887b1cdc2b94f887a24709423855ac91ea3848724646cb5587d8a191b1433506bd063448acb84cd1f4f67c8a13e4cd91b254e3244092250887993310eb1128c8c21cc6399068911a8795a24511266f18ebac2b50e1bc730875394c9348be57e1e33d17a2f4e166a0c7519aad126bf17a7c8f938466af50653cf52fcea22e372467d95d227f0fa66922a715610ccd3a9323c5c29f59b7c5985fba63a8799218c2fcc933cfa9319273568b10e11c2a76498a1d52d67ab4bd3d870aac26465708997aacc3c5ea2659a1cc7b5644cbc40e4513d8ae2667b15ce2142ed264ca34d541c4ae3b4f634ca5c2ad2d59697))
(br 141
(k 9 16 0x27c1e2a78e8ab2cc930c52f50e2fd233d926a7568b34fa148b82c49978b34c50b6bf53a44559664f8ab09353c7449ab429d6649a7cb6b504697e78a9c5594e464709f2f149ab462a7d0a2cc43aac9f0d648cc65989f22632646872da9c9ea2a935a8648c6ab0c9558c6a707cab4a15f8f92f4c932d569314eb348b7c38d5a2fcb50b522efd5fab5260b543a84569929909943a456618a2cd7a50c748f9263859ead192155a9c7c93222cf56ad435572599152cd9645d7e9155855b14bf1dab9122b31d64f56639f0639c989e62a2e5d2b54f9cc558314b94299649aac2364678a9c29e467397ea18e862a9cb30be5e8ed65aac166858b8a16f843c8cab538b14cafd22049a647b50afc265ea488b565aac318f52464671a9c355424a8a745d22b364855b1464ac429c554793a942df111468f250bb64673ae4246d55cad4628f5508f5255e23d4d5648b93d56ab34f9fc37a6e559ce284b533c7696a2c511234a153c8c5e86f29d9a4f467d556af139e3a0e78b86aae5da871173b57248ceb38d7a771235886aa857262a9d22196b1156c51dab907f5999e314b98a9d2b54f9153e4e323e1bc7caace7499dc39c39d26b53a95670a7c3e64a39e2e2f4cb7691122a759f2935aa1c5a8f92f5e2a7088ad5d6668768dea12adc2cf56a8c2b4b2a865a3853b8c87c87cc7d66a10c627ce612f9890258c54f9518bd2649f59ad4284b33f84a94c70932b34f866922b353b26960f9a1d2c888ad45e2a67870922ad7ccb46789188c65564c51111558a6237c997cbd450a62588df88ae48b89998a2a265f29110a25ea16f92d4c8931dc7b56b857e19a5ca8c66a6429271c5ced48c545693248be5cebb)
(br 150
(k 9 16 0x21e7f1cd96b519ead0f921c7b1323db2491509111269156afc37c659beb5106879927f4a81d4fed52b43fb2c49b7c1be75324fe7b508bf1f2f521d321ec65a1c749967f48acc5a86a95ab539862a64fe2d4245aa315327fa18438d54456a7308d355f6234d54c8d52356a7f658a1324b92f45cad5beab0eb568b92b5be3ac5c98a73488c5192488d53d542b30e1445beb93f8eb0a674829ae5aa7f15a749aa14e22264cf979cc48d35446aa24cb31cd153cb7d6a9f050966d57d8ab18a2465eb34c83265e99192d55a83eacc5aa4ccf56864a64bd13250df62269967ab4f6246a9923456c7610ff4b1664ed5b52d5b171292644bd8ae13556624ce156bec4d511aaad5969716645c7d508b52f5d20ee952442b9ce7ca4c8d25c9483ea4c7c9dc9788d0c0f95fc45262d52f2f568e727c2b4de3f93e27d66532769484a98b612b43eafe23431ce3345fa84fe2fd3e14256b3459b852f2f4c92f4443d6529aa5e88870cbd11aea643865e2b623253d8992b4a10f94452a2fd3256942eb04c8f6a1948a9a52a17cbd44453e4451ab90c54f83db15421664fb153256b85bebb19a4456a444218feb338d7a334b5314a9af44c942628eb33ce35a87599a955e8eb5c9d67222e43b34c507525d663ed8a71af4739aab9488cd156c51aa33e22b5055b7cb5889c2b94f8e12f48888d25dc2752527cc7c334c54392ee316a2d517ada2a16a88a2f5b759f29317a928469aa7ca84f1385be431f28892570b3d5a0f95592e0bd37a45cf5b073ca6c292a5e3acf988d2c6297239cdf948e7099489c29797d0c4bdc28883152e679674f3d5324d4f94456a1569f1297a9726f0e1509f2776f8f944456942e192d4d76a3)
(br 60
(k 9 15 0x38d22ad099c3cad3da8433c7f4a87cad475ac532830669ee1e21d5a1bc8787b649fd2a37ceb1cc39a1d3221c7f48acc1cceb2984c9fe861cca9a867f65847e86876faac3a63a264e9488a1bf43da65922234347474a4429a861f28ed0d06334f6ad75891a871d24426506319353e50ead1f2c96fa9c9982228ed0d6a8315a4cd7e5c9edd62e4b51727b32c5a9968319a6a996b33f83ad6a8310cb36f8569ecdf39a7c122bf588cd47434b254e0c2bf38ccf0c93c59aa7568b319e71ab596970ad3a49941a6629711132e92985c922e9297113d859a9a948e78ad4c4bc4c1c3153e54e4bcce5e1d31d4a41727ba6967111da7ca524a6224456b4b12944532c90b95984ca45f2e7a184a50f9ad4c59d2c94d0dbebb16a1c667d4d7a2f4cf588eb488b516f47d336aae53e4cc4bb2c46921245aa285f2c514d4b8a79196675af45aa3291933aab3d5a286ad14eb513391ae48c97248ceb25ccf1e2a7569c6bd12e91b163a3acf9266a2953a6c64a19667cb9d76a30834f8bf19eab16a355729f3985ca7c91992a71156aaacfe33c4bcbf8ad2c569d31911120e628ab9d7627c21e2a2d59e1aa87599cc3ec6a9ea8aa64ed558cf0915fc55625a8913d5667f1aa5583c5ea99598889119aa64ed56a5d9648cf916b3129a314b5988ab0ad2e53e7324c568f52b53eb39ad6c4994e2e4bb4fccc2fcb93c45d93ee1a6829d22bf2b66b156f88a99e2d4fb7c935349492334d3e9198ebfc5a8ad20c691f5622b4a68eeb1658f962976f503bb2d625d98a31471c546292a971c6b35eb845892f4449ab9d760bf15254b322ae35e8979ab233ed8a910911225f9189f21d1929a6abd5661d4d5448a6bd4a6c646a962ad8aae54763)
(k 8 12 0xab2cc6aa444fb2c5f9564f8bf2cc9f978b30ff15c8767ad596730c9538952856632418daa915585aa7c648c92f506a717a428c54c8912e5aaab1f8b9132355f6122b976aacb32aa4692a508f54cad5967f142559d2284ab4295a52ce74c8978e641d2c214e92b50697c648a89998b9c7ebb0ad2857e24c730e6b91f2b54f8b917e5e9728505741a44133315f942445395c9fd560919ec8c41c65311358aa625653191de44c64644c454e09f39ad4536328514e4fa4427e62555c219555489314e5427f59827a917c88398d2c98a9b195db7c4999e2ccf933d4219f1d4d42ed12599f34b5a876b2ccf17a8d0a7418cf56a842f69a74a22b5918bd1725e9972329a97c542ad72263110eee15da245e89f21daab38c88d15a62a7c9888917d22d50e162be5f62444c83ba24f95ab3427d1259ae48a9661c69198af5cea3))))))))
(br 126
(br 87
(br 104
(k 8 14 0x12632d2e7513a8109756c4450be44f8e62ac87299262ad46ed2aa7a8f9929115243ed062a99176224a1c54aac8dbe556363ed46bd19a7c9235e850d9a50d7a670ea38d02cb4b89d21c44922bd5f88925c4893e32d2e6b55865a048ea828cbb4f95090c9ca365062e3c51748d418a923285f22f4950bd3395a65a5c5d8751a6aabf88d845092e498973350225c1d57e9d88897284595419b941a2a1c93123439193aa7dda25cbf24aa17c88abc4b2a82fb13a48afc514224e71533a5d7a5915a25cbf4e8f12fc975e865cb44a865a568291aac6697af10915e891c7491be53abf358f12fdd2274990e649946bd7d89f13e43be48e9f27519a9950cd42544a9f277558931f29d5f84f8ee51c8cf95087713a554ea4a99d2eb1)
(br 80
(k 8 14 0x145254a514b29283251d2294d5a48f912b4192bb49487395a4a1ec5fa1e260d699a1e32df2368b9ea1eb415263a928571ace38c871d051345c8bc9438e8254cd5a49d31d4a44a4f66f94719218aa9eb414944f9463dc652958892d04475fe6ad24a7a9329282998d56090f25d7719799f4529ea9ca4a495624a438cd566ce5e617e871925da9489bd45262e89b366a99097233238e9761eaaaa5cfb48c4392e25daa3ec9748cf7196489921c6323a6a9ed7ea7)
(br 116
(k 7 12 0x40bb49912a5694a4cb9c43d1914f614088926a52889a2ab44b94a5989753a0682588a521e8eacca70f2ad78af44dd298792e14c3c9293dbb42955a7d739174a5f6c126e22a7d37de24ce1e2531543d177d8a51f499bb52ecb0c1769154d53245439983354688dd04a2a6af15e88d27562bf)
(br 86
(k 8 14 0x49c5c3daf478a224317a64a8217aa788d844b992f324aa0a9229cbb32d1a32cbd7882264a5337ca76485066671aa6875f8730b6318f6ed079318f6a74b92917e73a4476b0452925608f591a2b4112353c44929be468a724d9229d7af1a184b8c92f646a70c991b7c4b9262f52232ca290ebf2f62224582edaa9642768d489293248abe5e28885163af12ab1114e5d92671d0491a3aa0a221965fc76e243bb8ed3e443c976597e64d04949f24948ed155564bc4a287393f5fa464bdc6ab1114a6492ec12c92313d505c70f0cb326828898297799f47c94a24d921cea507573a82458b8889d4a50754b93e3c526c93e9be12e64bcc38e8288cd532b3115465829b93a584324c1798a5b0c665246449683174a5e2fb)
(k 9 14 0x1171f63c53a66cd45d9966099b1519239cab32682a517e3349d598992c47cbc4659925fd04fa39c5ebec89a2ec91ce559921cecd2f4a34121e5e992c123a6599a1f592f144c9412e4894a6b064d151a1028952bed962447da34768df5ea257e1aa64c8cbf0ca52a5c5fa464bd545f92e529ac113455e99a52bed4e14e4bb54245be25c8953af4789220ae657d86553a956630458976194a512ed564a9c52acc6088d548535aa9358afcfb190589e2cd0f34b87b91b254e3c44088bd0c409aaf34b81ed227d264a791b25662ac559235052e50cb364c5c78956df12e45c4892f29505922831d789f5961493c63a9d1665da64469411321ed52f13eb243589d24c9713adf2c91513b233eac57ef519a32ccd408cb2fd2232c94afd622652960897132e72ac8a87d87b2ccd0ee3e922bf13243c6aafc973e9f6c1a091508748a1ebf14e7d932cd7886a9632912e5597f412268aa2ef17a85fbe4f117e5584f976e72fcab8da2e2ccc1878ab43c9f156f38ad064a2aca737c53acc4b8df558df5988d25c469aabf3e90c29596668ed1451034d2475533a9c2368a789aadf5e8fb1aa7d609645592e2ccfb6588d25c2ae82fb2cd7a038e83234692e7d3ed82f312e39c6faac97358f12adf6304bf3eac63295)))))
(br 96
(k 9 16 0x3facc5f906bb0b31ed3a3cdc6971665587b3cc79c8d2e87068bcd5638cf34b8a1142c52b5464d54122b3726a8ad248a8d188d54505a3190c52b6662862e2fc2851b1968d14998bd0ab88a35a239cab285333139850556c53a450556d11122ad8a2ed7e282ab68cc4d207356a5c325424baec508a4aaaad738e38ca8cfaff0e35993e27c8b9da7d8ed5087ccb4594cb410a179a2735455a2ab050957412c62e2c5f6b33f8872849f0bf39e2e1fdf6b30aabb511464598a19ac5cca2848ba32d13a8d12b62a236a16aaace61926aa843ed2ab10e67193b3e59e11a7338d96ad1e6568ed344ad65aac629458c8fa204b10aebd7d932b34b8951c63fce34bab4a2a6a64a844c8fe1f4994bacc508d12851a4a91162a7c1068d2f5a256868bb542ab5d8a12ac1dd764c55571b9c4a4c50a1469cf353569217e7b171a2504753e64627df6254892b4aa87da0b8dcf1518a12e7d3b425cfae398c44509c61d6525884a8ea719f6220de952ccfb10671acad15ec65469118a50862a1ccf569251173ede6c53f8629427f0c52b62a1e6fb2b4254c2a18c9cd3e284c50cf419c65587dc551939ab47d94238ccf56bcc46a824ac919f69bab4e38a9330fae3879173ee32cb4b8628fb1f69f4a91746507632324f5197d8773ed8af3137919ce7d8e78d8cf8b8a09f494bee32ad5188ba0c8ca5c71c3cb19462991971906e71063a47d4bab425d5625c838790f2831545dcec507745d19b191743d19a6a843ea3292b2576a5)
(br 141
(k 9 15 0xad32c192cb3456214a67a4d5a9f17a1eacd2f646246cd246bd7891350c3e9bd2364a9c334bd568cf29d2233c9294ecd4f89324acf0896692348a9d92b30e3568488d1919accf4f8899f4911eae35384f9f4505528709f4ca4566bf050646679f4a1091ab59250b153e45cd12b4509174955a8724a6899e9f5f8bf09168b2c3457e6b196a124a68b155617f6f17ee31e264a2e2964acf599cc246c939c64942b14f8f114ac51e63d646c95384893ef10a7a8489a4a4a2967a5c52545ca4a9deac959889324cb0915e996d1196a11253289127ac94486ac5ca77aacc528a0bcd232ce2e274a12954e1127c94b2b27aa4a82f34c9a2c555894a92264a72cca164bd4558a6284e62c43d8d17ca852629dc6143525418e9631759a457e7f0f532cad29d6229d7a19aa712a53af41328bb3ca74884ca4acf4facc21d96294f966852b8d7aad7884c4a766ac429d9ab307b53b15421c6ad15abd738bd15a98942cb0799dd2632cfec555a8c538d129a9da9cde4c4489a2f9294b31669f1da689dca70fa3e5227a94d2c5293b6326f508990b3509fc59a7c3ccb33da9c50850b34f5599bd921e66b17ca7262f509f4a95a1da68be5423e54e910a13f8c51daa13b91308664d0d4ea55596519f112c649bfc71966344b18a93598bd4283292666226275678689d4e38a931345f2915f89913276d8c285da7105f38d2266c5456862d253219a9576a4af90ee464b15844487f3295741228a164a95cebb)
(br 78
(k 8 16 0x2f4c9314bf1e2a70979b9e2d103c8b396b14c9408f54f4678e759d24528bf67967710a52cdf6234d5918b3738cf2ce5b614886ab141cc972ce9247652bf1569192ec95094b14afb0c99ec8d623ed2d16323688e93446a94b491495fbd52578c5c789555f879aacb32fcb61e2bd246c92cc98afdbe17a5fa1c649f462a952f130f95984c66abf43865a7c6487f65aac1ab2312735988df7cafc4f83c67adf45cfeb348874a62cb29213f4d98b154b0f17133c67a64a71960e6bf67bb6aa32c6f94ebd0876f854d54fabf988e725c43afcbcb24a7a62bca651709764a9c29d9224c875fb7d8a10f5f8f962a1c4b9555f9f5a311)
(br 150
(k 9 16 0x9f119409c6b313e559665b0fb33d5a4f843a847c99ead5f8bf33cf310e67b2d5633d41264fb25e6593d48d6356ccf17599cc354e3598b332d261269112671a1cb61e665aac2959eb3079c3d1162a7c468cf4bccb39c7d99d2243afce6129474d55997ef51664fa945597e876faa45e9114f88d26439a1c8b87b43a857e3d4cb17ad117e65a841c438bcccb5487db2d421e65f4c879a654ac555843aa43e9ea951ea1bef56aa84649f625440b14bd8ba443cd1d3562e292c54c4a187a95667f03eb3d5a43d112ad8a16f7998a68aac3459ead5e820c689da7d9ccce3c541264fb3b4a0b8cf6a90ed2647d3da84489fe7887545cfb399c6ad5f8fb0f5314fa7da2e671ea2b57af35986a8fb344cf45d525588bb156612667994e356a442a4a0ab48e8ada05aab38bbd43b6323ce2ea565a5c45d114752e475116794152881354a533d6611d529fe295561427f6ac5c8b932689c655c458a139628c56895b4949462c442b54a3442cd9e71a5523190df5698a68c757aa312e71862c743e99f177f89ac4c2668246c5c569a21bc7d345431d7a8812ace31da88a2ea30c588cc4949e6a093225e2eb312a569a2f90ed4a9175688128651aada2cf488ed2928ca048bd8424b0f157134a95a44d0f62d048ca1f3112e2ac97568ed3d8974c90f6fa854abb)
(br 159
(k 8 13 0x35632cd1f67899c244a92b50ebf06f23257489192228caf4c943aac7a94a4387d17a6287cbc55a64a1d5211a50992d56685f9932917ed517ef1192ab48a9c354f11f6c50e9345e2bd28688b254e21c8ebd420c9344de26a8a771a457e131449a2bd32464b141a2872958af35585b3cca09f678c543ec45667f0c933d4e2c485688d11262b4c6a71aab39783357a2b4c53d51964a9c3c4e33e90e354e348afcf62b4649a2ab06ad84e32b4f5a09f6b379889a9c7d8992f4ca3d4cd6aacc44d19232cd1f566768ad2c5a219e5ebc45f97a59c64888a535632c95390c54d1338d7e2444c9f566324f518a649f49d9c6915396cce970bd087a0b1458ac2a08ab68c8c50448b558a688813559afb39e2a344c5888cf1aa67acc568688d140b3ce341852a0466b54e3598cd53af632a3)
(br 177
(k 9 14 0x59b342ae622cde627d9691155536328889f1aaa72cc7aaae8220c29d06ab106b348b7c5f8c92fd3e17edf32d5621d66730ff3553e3254e284e35f85297e64942d538d661a21334162bfc3554268a4450899262f362a948a83162b418bbd5567f1ce8c9151bf1917d8a9158ca448ca95563cc4cafce71e719718a4a2218b15a08fc8a992f30a741a5e79c65febb1cea094918b413fc31692d58b86abec13ead3446e43aac449c61c74156b9e2a2ace78891115640ac4b31fe1bdc655aec419662cd0e48ca53b8b353af632a313e558b37989f658ab09156942bf156f315a2951533d5659b2ce629c5e98aab14e59844af4a0b1462b4556f319a8887a9a2b18ab2cfe0cb1ad629f10ebf29c789aa4dcd50bd48bc62ab31314894a44519ad8a50b148afc4c51256af42f522d18aaadbe0b178b3c568a0ab50e1dc878ca22cb0ad19e9511943acd224643ba54438eead52af435443aae2a2ae3ac5519e443d624555a678c91a232596b1126324e6ad4f8fb089419aac93c54e48cf13eccf232738cf0cf3eb2de2b119a14a6538c52c652a464fb26a4a8918abc5a21fe718e71533ca09e2a556af4c55187d1c66f26252a0c62b241f488b15fe265c6e75d82c478a662af51ea133413e8a70e69f8e915344a78cbfc718ff3c4e34184d4f943ab47c99e9f39a457e46424e828aa22ad89a8bda0c55114a92537e333717e73b8ca48226830f9ea627a864b3453a9632d5117a4a7a24a8ba3a33e2aa53347a45eb64946797b1545d114a843b2c58b3452922bd8cbc56667)
(k 8 12 0x21c598bf1669f8aa443553ecd17e24d3e5999c27d66559375554f2528ad4c9486727e2b43498a1c54f12332953b7c8ea2214aab769439496b1564f967530d129de3438a8f927c3453eb11c6a70cba988abd48aa4686ab0b13e89f254a16688ba1f292871548accb61e6ab0f579acd111564f96618aab79c56967f15a5894e5982c5a35350c860953154abd2b4569a2b1998ad14a465233c59a314f564a9c43922bf3d8cd344c912a569a2bd17a66acde614a505353b55b1515b194459697292928b30b3488ad52af6321671919e59d56221d2bd3163aa3))))))))
(br 127
(br 138
(br 121
(k 8 12 0x4c54327a446aa50686ad13d4c62e2e45dab43794e1327f2f8b19fdc6c5a0aac3052e57a7a2b65a20cab15f330ab578f54bd0c4b963968cd8d95f3da0ad42c67a304b1296bd9893d282f5282892d5723544188955d048887d27a7a9125fa0a7d8a555410a69f4ea506cf4947d5ad3172535764bd7a2422e4892547d608a7254b9242b89f502254a770d356a52c2d48d355c6358e33ed8e83190cd578d5234cd329354a42f99b4162895282c59e8336c6a5cd4314bd30481a4d340cea307f5597d8a172a313d5851a4cabd9b41448a758e32304d32bc730875189f3992e4914d908c12c6527514157b355afb)
(br 86
(k 9 15 0x68b8c539a21cd6b530bb498ab1bd463449ead4e7632823556a68b4c3990646da617a491115a88da5e93689d6a64455371a66504b399a71a9c4991ab50631cd2e2ad2232d0e4bccb46d26d12cd544a457d04c1ab8e34ccf130465b469a1d4e31264bb46221535fb2c4bb043057e32de2305a74d17e739a71ba488dc752f0f978d3432ec68dd067a12e519ab4d1aa9497b2f09368887a0c6e327d0d39084c90e55d8d1ba08cb0f960d5c5fa5a69d34499ce559a71ba48671c6a332e6ec51e2132af1829f5a8c10e6af999067181826f439ce55d0441a9ca095e445418d95560ad5460835aa8c1d4e63dabc2d452b069a52e228da7da71f03994669d85aa1ecaf09727d8227ccbb19cc0a69f2487b3ab4c3c5aa1f31f60a8e9afb041aadd60f943ad45aa0cab0ce4394efb5187514621cc63452618e96b507ba0bec3dafd5e0d275282cd14ef90f1506c69320c2d4ce9fa5a3e43e96a5f60a8c608c17c9c6669ed2f43)
(k 9 14 0x5fad4538bf5ab142c57ad1132528a525a995a9622d4b151b2c29c85266362acbf2bd961f48d0af2ada2bd60a2215653c6c4bd7e2f5a262a6457956c118ad51560aba0b8d5ecb0cda08a4c5ca72c8f54f45e983193e9f63ed8aa3b1a44628c5196d1529ea32c69c6e7a16a951462d6a6c596868c4434d7e62b54cb3e8d532cc566849946b92366a8fb65cf43e8cb146d57dc644c89965bd4659ea264cb9e8cb3e99ad125a6a99688868d347a9a341a189699b414d446cc15f91b68d369226428e831b32ca0b567ac5b181828d558c533533410bf4c9962fd194b582e1070b15463ecd1658e12e5192fcd160846cd39e97ec514962bd4d14cd3434d8a18a5c8fab55f9a311aaa7c2d4a78c873b8cd34c53216a68d4c9316a5368227da2d305f1bd6a559cea316355849b15ce5f9611d4f969a663639ce31a2d304ca5ab52f6a6265a671cc6222e45297d468bfa68bf38e5ac51a2bd60aeca4aaaa1853bd45a95669ae434e36c55185a94ec5346222fc52b445591b19d2619d461568957ad59613e53afc78862d8d43a0cf5ab1d)))
(br 142
(k 9 16 0x67ad4126eb2863a9e6971264bb3d1f5a8e353ab4798932aca325628e86975a94ec51aa514a2af4d55382bd131f13e4b92617b53519e67d5ac64448b5678b54b8cf65875a0c67a4c19cf3aaa8656cbe71a5d5ad11962d50a32c5ab554224d1f1461d53f33156b517e649565e94366a9d5a19aa7172a332c5fb546a94d2f66617aeb25caf28c25daacd5389f2349318cab5aab67a0bd3355a6a946a705ed4d5eb1ad63213eeb25ea1a5ca1a3ea516a2ac33a4d9ecb68bc429d49568a3242ad137a6c458a0cea1cdda2f90a7788cf2ecb93154628499c7d2f46c266bf78a8343568345e2648a324d6a2bc534b2a1ad4d155a242d55e0d6af55a94b1a862d546cf658719434d0f1a6ccc2869aa712f176a818aab2d513413445d9a668a8434d5f3f16a28e6e53632142b5345a6a5050d55769714e4656acf79bd41a3375084baec29d76658af68a94d50339e69768af6322e412eaf6888353af5e22ecc52f4d1738a70cf349634522e1cd9f351d44ccd139af4448932f4a74bb544494129c1d4ced14b8a775b157ee9)
(k 9 13 0x334668a556cb45fa8a0e78fab4539315ab146989f4e95a66b466a0bf5acc46aab65af92aa2ecbf9884c5e6c93c54e3e4659322fccb28c4cb4e9b315a8529334d4a469be5a2f51aa4d456cb45155a98a5ad57889eca4528f3a6a63411aaf1146256e3658a36a83e942974c5e72d7ac5c4bca312e4abcdf612f568bb2b4a1519e6e15a8930bb41926ad32c2969a12ab52367d284978ada6bedc2a3668a345c39963518bf69bec28c7da4e9ab516a57839a7c4bab57e16aaf09779a9c2b4a7a6a8d7ae96a8f33549fab42fdaa2ede67d1aa5254552c6491a6ad35e7170c94bd1b568cd33d4625c4fe828b8e3a6abc56a8daa33c57b2452a622948da6aede6a729a19ee15047094b4d51833ce2c912e67b855a106a54c596294cf2821a64bd05025089770d35e6b57ac647085d99e695beaa33d2b09367d0d7215a9312e4f92651897255e67d8c8cb1265d93eb90a3b0a96959893125dd22629929c20cbb4a9d2b5079cc5a63ce6ed112a4c62e4c4bf5acb57a296b195b411824c5554eafce722e1568d2f49d2b5a2d30a65f8d3419767994b4dc51836cc53ed3a689f3cc498e72b4e937182a29a460b855ab50c93ce629584bd0c6092f2b283315aa2f2d628ad12e51c5c24d7e0ea9327d7218c8f9cca30e950e8a1a6aa3a66a9356ad4989192fc18e8671b268a1925fa1c4bcecbdaaa9dab11)))
(br 124
(br 138
(k 9 15 0x3559a19af337c9b9c6c14acf45f8c16a8af1267993e7d5a82ad7689528bf069a5ab56797e60cac578ab52aec69bcd2b250af6681a74d5053e1a74d505e695149918f3a0a9d6a25aa0a543ce82a75d879b34ab040bcd9a4b576b51464cb4d661c72f13e5dc6c918932ed6adf5fbd451873d8458d26528d8973ec90ad5aa16b374b59e5254346c969cee306fa0a5a1bca78f8975052da1aad764954346c96a36eb12624dce0fb2d5675943abc75893578f125c789aaaf9e94346cb114ef1a49f450e4225d6228651a0bd44bd43a08a0d0d2f9e859c6c4c94f43a4a457e25c1f52e5a8790f273c6d3e1cce346abc51892a1c39a355e1c67d3ed2e4f8ed37c9755a945066e7191f1f6929160ab46f851b35620af76a657e3b42ae8276846d32f596a54cd5d83ed341438dd34fa335762242233767a9a7d8ea8c24c9f3a8a728c7a99a3ea4c3c5373ea7e9a4394d1ea52cb51d55b7d6a2447d0a6a5ca33ead45c65a2872d418a33ea9582244969e2930ab60a1c6690a2ad2213e6737ca0ab6a5aa6a343c7c2ad263c506334528f23a9652e2ac66ad50f4314d6f8a3a1bec4b89721c93578f14f89f1e2634a48716acf519f55ad12a61c6bba085f8cd739a6bb978719576334d4688817e9970870a64a74699abb0d116ae1a68e766a7c5393768c76362ad0f27daa12e5994621e5da355627a8d4fb8427eba21cab9ea958217638d2e53a64a1a1cab07199d3219ca3438a355d8ca18f69797621d4655cfc4ca22a09a31b0ab21d4ac156846b843cbd48d8b328dc6384f55584ae36559fe96b5156525464f8a353c8ca4a7b0f0cd40982fb0c15289ed85417ab4de6c5)
(k 9 14 0x3ed2a629a2f30b32acd32fe62d51415d95aed079ca4aece646156ad15e69b5457bce82f50e3628d35d839e5278b344847db853ac5568ad0995997655b158218a57c8c5798afb79878992b314175aacbf0c53254e558c959b4c34cc959abdab3d0af0e73ed3a671c63ed3a7b5680d29756a765e2bcab1572b2b434d56c96a876b9c7694956d063638cd51aa56aac5994e57c8c57bede7350ad2ccab15aaf739f635497ab5e235421576ed1662fc29d0aab758bf11f284ee37aad7629ea9a1d5eada0c94668e1628ab688bb3465a2d4ed4f443b455e0ababb444e455cf55a4d53968bb45693a2adc2528599f4a59eb158212959b342ed5a5284eacd9b3d0ab27e3a66b45be15a68ad49e8bb13a579773d4a9292429d569a2cd2522cd3a13ae1558b19a7498e82953ab32ecab9eb15e61e2af304294ab2bd92ad1f6bf1e2a09411327b568f10f14ec84fa50512b31293e94ac51be5096a2ad8a294a6a24969a61e27d4ecf56613e9121d7f316ac3c3b45387d5a8915fb56621f53126a1f56b1d131a2bb5a21e69d4b4324f34ea3a8908196a3a474f34eb4421ccf3ce6e7d079d852a2ecc94491d275a31f13e15644a747d64b540f142842aacb2eba185aa1c2beca6913757c756617e67cdcd51925fb8cfa051d055678bac5a89d64abe3ead15e739a62bd7eed92829c9d2b66a92a1d8b11))
(br 125
(br 138
(k 9 15 0x5c956cb17228ca1aac9f68b045fb540b1a8d73675569aa18d52ae4aad15a2b5aae72c6166af58ed62bc731615696368aac9e8a568bc45684fd8d2bb0a9ab96f89e966a5166cd244528bd48b142452b9892bb0ae4244871cccdb0ab5aa166912bc2b522529ccf109f2b54a314bf48b544fa5656ae5d335146539560cebd3342ad4a66b2c5c98ad550c234ed438bf2f8ed3aba5220a3a6ae46287568b7c52972e914a292ed5cb0429428d56b9b09192969ad54f8aaa836150c28c671cd4a28d734d0438d533a8c5e982735284f9cc4394ea35c9244fc5e9ab45b08f10aea513e57946b9a6a86751aacd56c8c1ccb13c5d23a4cb878c10935cba656146a1aacb9141a1bc55a4c53d0d353cac50d56539469108729ec2a0ab5ab17060b454a1dae925acb14a3e9da5eb05223a45ca334d878a51bea19a44bac44b922d510e0ae65a5c875292453632126af126b90f625cae58a96c20cb4b95c789827b12eb139eaa75155a6c3d5b2913e52da612e4fa958232cbd15a4ab055e1dac1232449194aaf4a0b1502304c502babd962bc9760ab65258c4aabc5291957af42f51256b0452b15562c428298a259ab31a6a70b329cc152844a8ca748b1425d6212ecda089729d22ad6a86aaac5e9aaa30a3338ab28cf269a1c8c95a464ce2c2a0b54f2035d34e68d14639bb5829f1461418c8525aa6344d8cce11a4969a9c958539274d8c8468711cc7b44af450526cdb08933b4bd2c290a828d56abd72f3)
(k 8 12 0x52845d4187a95ab250f3295561a2f3079a367aada28f329456982e717260b565215aa5304ab3564a3052515e6998290a4aad05b57bce263cce913a384a53cd56c11d27983d9e7556085cafdab290ab5e97e2ad832587bb43565a978968b369b56521ab350b3579aa5293a2cd9b25878ad4d4a2a9ad50bf2b5ab2d4962ef10ad28cdf3cd2f7089db7c3d8936f9474d3cc3c52679cbd7a2f45697ae1276ab09fa9aad7094af192825caf70857b85964bd46f166856afc1e6a557b2c15ebd7996312258de6af65aac123554e54628caf6594d1476329aaf79ae5da24ca71a68729a15467b1a5a6498215a9f25ca72cda6a50ab27ce619d550ab4d4b546b906732cb34b86725aad51b35ab19))
(br 135
(k 9 15 0x2d52524a5a89d62a462d4ad16b194bc742e6621c7552d65a2d4b91be5696b193463a0b327e9b3753c27d8259d5427d3a96cc58a4dce392c44928c505315ecb3e9a2a58e8970a56296a5ca7c9992e2669eb2d4aaf08725caf4993d3facdaae914a344b524a35542af66852a3eab5e8a10a12bd2e2b4a152ca5760f2ab232556229f246af5c8d5292aa9ab290ab90a52ad17629556d1176b960bb4629664655515e166c14bd255a232b304baf4a559a248ca7a95282a4a9a9eb144890ead55824c27cb366a26832529b1914b44cc46995e6289f0fa56a5c484faaf6584394b6359cf5aa2ac8715627aa48d52b68257468f61233347d0e465494f526af29256a7a536329f5c8972bc4b88757ccc5a8ad2d52e14939ad4569335527a7d579551125ccc4c55591d3549292e1a4d543866a5cdf4159d8dc715125a0ab2a4856c54eb111a9aceaa0bd334d537ea69313f33a68569aabf27c4f8e93557e730ee3353e1dce63352ecb02956a5c9cd3e559660b32b57b15295264745593e598bf49c54f2df0d12d52e5f85c8a517315569cc5c95a934f89ea32334a556a4ce35999ec632d35252569d22fd35988599bf299eb545c93b4cd5a32da235468d55d216acb16a32cbf2ccfad51aae91d658d66df9ec74294b52b53e3ac68a95563ad7e22ecd59c953a0d15ac7456a33111a22cd235a8b348d9a264264e63fad62acb14a2d4d18aba44756a47d5a2d49529a7d9e9170b349ad63247459cf49ec55d2d51c62851f528659f46a93252ab62a07d6a95a66a1c9aa651759c955ef1)
(br 136
(k 9 15 0x97aaa32464d35388d68871abca725250dc6972aa5caac5cb4e2a15ec934c2edc2ab92ab41553eab4d1a28af09757dbd2a0afb3c64499464b9be48d4e28da3558e8892549115e69ae47b1a31d14e8ba366a1921e556e12be4a156890af25ce655ab429d56e31561f5a6b98aaf424c979691b274599572d4388ea7469c6c8fd84599458ec64968a2b4e2ae928aa59a655c955e0cab31671912e5d982ad709612b449977434ac9188d27c34d9e93aa853c8cb333e331d5cad43f9465382cca3709fc91a9c599462754e8709d29c95b05157094f4ad729f5a8246e33facca76484e9252ba5a468a78e88aad52516a92cb53ee1095a7d6a53ae5560994f94e9116a4ad4eb969b145d9192ad7a13ae95a892aac74ad59626e9717b190b15e93146576ab0e18cad52a11b438e6b534c70aac69ba52515591a9a67c655a21da20d64f94f2314148eba4645dcc6ca0ca3acc68a12a898a832a344f8ee43a542bd1a28d2a5f11a4393e75aaaac2bca706b60a7d1a4092633c8fab50e7484f926cf8cad572ed)
(k 9 13 0x1762ed4e689db2926a4e44b556bb1c64b556c9a08c52cc7893a71afc34d67390f14b9a6c997896cd45fa720f72d5d8eb64ca636991064e64627323578cd599353844eca44c93a835f896cd4468a170d0425a995f92d50ca576df25a243431c33991869a9c788cf6497e930e178a5e5e46c37e5b390d337eab219a84cb34d317e69ae457b8c9692569aae8202ba0d662cd7edf1be8d8832ae5abb192918b31ed7eaf1621f4993d9231e2969ed419c878a765e971411327b9c89797b4e52ad1e2919924a494b14c96981ee6a94b4c568999c87b64c8d5e2b44c93a56b4c578a0a1da6c95991729ced1a6a0b143ca5a29da657b25560ab1ee4621d66ad04cacd2357b257ed515e4b85992f2f4d433d425592f29969294be3216a284feb30fe3b8debb2bc6899a2ee522edc69725a57825e87155daae821424e9aa7f29cab0ab276862ce7e970f61ed9a10ca764abe46f3)))))))))
(br 139
(br 117
(br 134
(k 9 17 0x2232d24a88cd488d1487cf48895752d7b39010ea369ad469ae42c6a341b043066a69b149b9a624ca320c20d46d3b5a26bd9c8adaac47982af2de1e115515e228af1acaf4b086fc6499ce583350dfa2b845a8b99a843cf55b182479471fa2c455a15796c4d3b13551d2c1e2df9a9c2a6ccd768d13551850ca451a34509e21d56a9916a78af672304991e2bd125a4896a6f71a2b855a3c4535e333078a8ca637c234992065aa3418bd265674b5dc2c7aa624666a234a12d432bc44b9225c8468e97894d2a5ab4c74982335465b8cd47c66721825bc65764a53510649ce45bc645b88cacd1f3d878bb28c418cd45a9cb708b5ba5c8da727894d22c488fac18c85dcd61e8f56ac420c96a8cd3a4859abcc1060acd6a224419dd43370a18583b91f578f85ba46c22467b2d2665194b58c8f599071914e042e04d34b518b12662bc7e47d46a115e1fd46b93a85794ca30a751d2c3b94f5748b4e7225a6992d18ad3b8a44336929ca8434c3ca5e928c8336328b9cac49c92da5c455a1fc534a6a7b294c5675b87b542b66614d9ca8b3b0ad37e8b338c93d12e2ed1e5ba7a356b73b878d32b53b0ad9d8f599d345b9be4ccd356d15e256c284ada6ccc6fd145e9a628c8fb1ce450a8a33cc52f4214eed3a6891314b7a8462a3c509e223d62adacc6e6f1d)
(k 9 15 0x1232bcb72ec2b63a8aa4a9324a4551d24ad5449255691d35632b30cd2b51b7885ecd462cb5d22b4bb1e269a5abd888bb069cf52a34d7234da33927288869a3f11468d35888fc451ba0ab62a266ad1314f6af1b14a3c57a12f2d62ba63a0b541a9c245725092ed3020e3ead0838fce696a36abfc668598ad51d2e4a46cdf15750c9451b1446e924de8aad8e9194d42aea5ace1f2511b4e5339bc75d2146c5047d866ead0b39bc3c5994126f31449255689328da2b58a8e93442cd464e4b714d8cab68acd0b35196e2e45d88351b457a1615ed141cc83a58838fa955b2d14d8c94d568ad26ea3688a515abd74c74525d25c9122ec20d7aa368868d045ed255b15039a84898e6ad5b91d14c831495eab54628aa6cdd572726492d56d2d66d578c2c5b90f9ea32688d374874b4e2a2ccb93a427abb4ad2a5c88eaada32d0972be568eb4c1826fcf52ac925a12a5c967319a8953a42dedea5a36b39ec3d7a30443e6295344e90b73a4d14b897a8cb75dcb49796e3a4b795c545196f1d5a8c92ae2171ba4c3c53caca0c54979417488d12bb0b85bf2d16e5d88d1d26fa37418788537d933d0a4a16364f5be43c4f53b11f5b55d05d31d62c2425a78cbc78992d5a48b737d2f23b574842edbe6acce82282c9176b70b15db7ca099258ab47890655a4695850abd92d5a29495045b9ab1d16a19ad58c85ba328eb55e21428f3c4b9a0ab492aec51447d2e4a296b36aa36c98586f9571cd6f2b052d048c8a1a0a35bebb32612f5))
(br 135
(br 87
(k 9 15 0x14121ab524a434b50f35d88f4990d99cd51a1cc479d29385886ad63b4d11e5b8b723daa4988f2dc8e88e9c28d86b2c9da3ad5998d579a5c799aa569963e8fd3cccb7d85a4e61ccef1b2dc949aaf308e9ab3339b2d42073809e2bd23ad10284e71d99b2dd242c3f50939ccc4f666f31e2648569fa929948d66a4d1ea521a7091b2b70d849292e4d579b043cd72868fd2e44054156b550db183e91e74cde3a49480a3d0d70c5427ab9798e16588ac048ad2494a366acf5253e9490add35356ac043fc95424f54953cb7276cb86c8c3ccd543941474a08819eb54e63a4cb12ad50d53a8cb3cd02971e6872189925c4653d494d24ee3a8f5d86726e84a3c872964766e212cba79ce164d447cf4334b54089ea457a3a54b4129f0b1d25c8e98694153e4a17a912967b1d24a0ea40a5487a7840a549d202a59eb54fe0a633d5c9da3c94bccaca76b1abe5253dab8cd0d287a7c6d26b3)
(br 112
(k 7 10 0x4c515135494eea514a7993b14a73499c68f22a5491d4355a970e34c88d888b11164bab582435313063610d4592ead6582c66a9288d86d2c9894246d8b416fafc14a8694273ad88aa1ab147666b711b37e7656c7399829572569cc286525cd3de613244a2a529cc224c1294fe4bd3dc6bb)
(br 102
(k 8 14 0x16a730e69db7c58a3c1a32d0a69cdc7095a8529cc4ea4d5a970a53548f11e973189d1aa2949914a8aa351d35662868a513ad547ccc58e630b39adc56d1e23d1b4982b4e68f71884a2a52a62732363fd3de6bb13b338674ece30849a4b1a58ad3f51d2c676bb4788e962fd09da7bcc44a7adf2629ea9613b3d9d8533ce9ed53f94f1aa3561b3b1da5b88f3cd924057a46562405ab6911d42cd5448b729aa5b56324b1967993129f2d6abec3565a2c5014e94b4ee133d4b8f32dd1b236798b1c9484bcc9ec6e826914d5ba370b2c61fe960875b27a7f9d88d9cc5294243a7b550eb3)
(br 132
(k 9 15 0x59c341830d5f9195994950bb42e57a2ecb908f55af5122ecb12f52e1425cbb455af42ac43a84b9469630d609014f50d119508df3061a5cbb45c8e69d0e62af0d2267612e3990e1a4fe891630da5911304f3a7af5673514f598973048d90b398f3a7ace6a17e4b976c10b19eacdfa176970b19eacdda166e72624c522b10fd37c973051a739633586a546596e4f50d09986cc45c90e2fcb732ce63ccb75dd351213386a158226a1fe7a851e6bb132265d265a2273598cb4c459cf459aac659e6e311d65c352eb50e9ae9be50421d565dcd50d222a08ab8ed6d12274e32445ba1d2e235290bb11e53d0eab46cd438d321c6ada1d57416084366a21e7b4b27a1d35b8ecec1a4fe438cb4bd3d66c513a37ca7b051a1be79cc4c523c989e66facd7a0a7b8d2ec137c46bcc1dce398a334d9685cd25197689dd3446e6a46c23cca68ba677498e82ee569ac041971b508891956646d1d62d2456c8f9da57197e8bb32c3cc9320d7b31172e923a2ad1b18265b8e82c511b4386fced4b3facc718a5acce64382c4feb39da3e7aa5)
(k 9 15 0xd5272c50e962858afc0e75b99adca7ab671aadab3118a2b73b53eea314d53c8d596a5c56d3d9d8ed27486af4ad9a9570e93fd3c7ed6d8ab327a5266f1525a768ab2ecb311b9ea33412c5fa18a44cf4f14842ce7a2ce6b0129e4b6b62cc3996669dbe9b196a84869ad514f85c9432cdf9a94f176e3929411965b8ab9cd673d0b32dce62cdbe4bd3459cd5ab0124a2ddaaf10949a6e9958b74ccd3688f371a829ec56620e7490e7314f456e7a46e921e665a2c9734c85ab673a6cdc8cab64c69a9eccc2255ba485991f4d8c85b9a331465e33b0f3558f35d83e9428513d59b5459ba4fe4b85da0c5d885859cd6f4f8ea946a8d53166a46cb73561a2dc3faac628e92de1a2acb76aa2e4618a868ab6aa2c7683f8eeab62aed820a63b8feab077609e6bb0e6b75288d91b6a9a6871824352d7490d6a9fd664b4609ce58cd4ed123176c19a8b37393558c3429a9ea1b2334d162acb720286a2453602a539821a1c8f27a7f59b567607337e23352d48092d4d622c51ce18335469630d2161d29cd64abc451a58a8315054adce61cc8f101529427f5988734c4b6b673236479fd562fcb7053919a6799c6ab45b56623141fd564591ed5073479162b5263cd568908f24e671515637c3cceeab26679add163a52624c659cd1ea50df14ae9354fe1773b47ace3ab9)))))
(br 141
(br 89
(k 9 15 0x2fae4e15a9933d4c46999a5785f9a72f17e699e2b148878b846aabd5a2d4bf34c0de8f1fde2b15d8a7162912721866a58866d25316adbc2edc22b4d5669352d4d557cf5922442467a24c8fb7cdc4c537b7bc63b0d0d30cec99e864cf492d14d5578496525067ac93c59a284bf0b194b249a9aaf17a8a0d0c78a83250a196855da515a0d2458e2a3a455d26df378ebf41ceae07350aee9e4767617e4f56abb3cc4a5ea868b19eb26961a655c7421c73a5cd5314a4a485fd8e63150b529512749571234f428c534c42932b55d8b57984390ac564cf683090912b61a8e91d15a7ad2d57968af15f4b2822be6f1d10ead14f37aed6a2ed7e1eaad286a7aec1ccafa68afa1aae13a529227fa7c75e219c434f52f9fc5ce9ea591d2970d3d51e7317e9b86ac34f5b4abd930b17a37e3a1fdaa38457af4d526e356965123a2bdaa795f89da6f1d15ed5698a53845166f1d2ae9c8cd4769234e8a29c5cb4e9ad550898c34acc943d4cd6ad340d27f1ce963554e69d141ccd39bc743564634e6e14ed5a58479ccafabcf5923d50b19a989317ab54ac88a9aa52adf37a6c75e20c966d14fd02b5565fd8d579d9455a4a2d8e6f1d262559a61c3374c57f1517a38c2f4e6892b54a2f40d6af1cd1271a94e111239b346a17aaf3842a5925087f55a944a99250b34c2334a134d47252ae2f4d5698356776f52d563349519a852deaba9655c8e55a94d564cf68301)
(br 103
(k 8 12 0x4550146bfc7328c7e9015288ec35015c99a21ab50ad498ad47b24236024357221a29603638eaace614b1d2d480a85473710d5591e172ab2fcd6998bb334e123afd0fd3851a284e94c63aff4985aa548e96aad0e186a85472d0bf459762e45da955623ab729c86a3a7faacc62ec4757e23abf29a2e661564782163aab35d8ce61724359b2f22a808e1868ff7ea343f6b23f42fe0286a169b1d4990122a96848cd51a58bfc86b8428437a569e1773544b34295a216aa129e9f1d51bc429470c56020ad66bf563230ad8094a1561e2858ea025d88d29c9356c35722d4558ab24d4ab90859da9c2eddaa1848476924467a7d28496a2a8ecc5fed3)
(br 96
(k 8 12 0xe33241926aa84ad398df45435543010fd50b248aa16385c6ad45afc2fcb521a7e90b768fd435016aa84e62fd16b726223e1219280b4ca78a1b1cad433faac38ce639ce38a915434e13fd5a1154f58a509fce37986ac8c21d1a2627f6ab4e021db0b4046ac345ab84998feff9ca8c31848c346ac064615aa510d5688d80a54a1398a1798739db0928b012be4f6defd212589ab0d10d5a8735f9cf15998c9142f31ab0119235602959cc79a02ab92d39e56a1c54fe39c5095a809927385abc2bca57ea1a23431612315fb41558951c68f649415a5332123fb8c142fd2c70d469cd7e2e4255623b542314a1529fda6262ed08b1cd5efd0ed988890ee3995e959ec25cebb)
(br 82
(k 9 15 0x2dc5b9460eea31cd7664d2c478a7bc5461cd6e28c93578af64cdc8e8d1324e62b498a92566871d5188ea24429dcad5db9c2ed4b5a8f5648a115f339764778846bd49893146a8315115a4a6250cb1ba68253d4378c75561ab31455a6ff1d239ec23a52208f56b24e9588518ad6698a2c6655db9c629223155a0eec55daac4a95a748a72ed8ad311248d5a13b459858ac9a0853d4964976f517a3d57695176326922b3370e749478bd2ee86ad23ae9789611d292d049a8e734d378ea67490a4c759248deb2950bf45d8bba58e90a1ae4a127ae93163a489774155855cc462cf44f696f56486b28c62942bb1a274942af23a9ea424f592a719287699354748ed24254995d993311a2173614857664cf5cf0927a1eab78a8b715f235085064b4b48cb92f4928d5af8e34551d26671d366e35646b7125a081f68325a5aede22ec78976a586791a9c92a7a18c7324ca19b82a683254f646af6489eb244de8a9e8bb1fe4b5928a9e8c54569a8d2929ea8a0633fa9e9ad5276a18939bc7428656284d1358c5062974ad2163a1ac8592a2b63499462eb1d0bb44997251773d15e3f99715a186b29c5c98a7f91d055701)
(br 138
(k 9 16 0x2aea31523d54655823a8cab5c9fc38d762e4bd39d463d4a19e6b955a3c17a40ad6122d5ea1563c52346a2d722d480a359aa711e1fd6a7397e5b8f11ce5f96a7f1e25f9cebb0bf1727aad502262e350d1a8b5385e97e5ba445d943458feb9558aba3c5a8f5384b9789ce671c22d5ea2ad727f5188f0ad45afcb708f1fd72ab0e35a9222d5c21fcf12d572a31bd8c475012b4245623d55a935f96e1263fae4314fef5558f11015c9fc10146b15ea2d59a2ad73635197c2543c4e73faa4ad17a4691d56a3d7622c49ab57e1e26597ea92b45495a8f5b8709ea344ad5e96e2f572f10d15eb9c2e4cb25438d6e89988ad86ad5461d35712b091378ebd46a91d565d211aa09ab639885ba34d586ae556730b5669c218a2ad721aab95fd8d2234c5c8b534cab62d2de62e4bd19a2fcab5ed0434c3fae4bd538f15b8bd559314dd7e8d19ad580941445013348584ac04ed46bd55a870bb34c45afcfa50458bc51e62843b4c62d2c5597f579e85597f5798853ad415ab92d54e55bc456afe86ff0b96a99a34ca0aad2a50496a6691d246997e55d1b3d0fe12a8d264e634ca4b9d272b0ada29ea535498ea03373e89511222682bd0a4a4e569bbc4848ad4259ae747949425d22e42fce7489e2ad2aea5aec2c56a57e8b390e1469ab01869011415e976ab0a649afc5055a28c9524da2b508d2c5297a8bb709578ebc686af)
(k 9 16 0x32c7aadc32ccd51abc7a911405724755e17662bf45c9fa4957a6ac0682ab1114267a859119b88e9494f57709a0ad4176ff7ea128e8d543602bf101434a2bf47e92580c755e0953554f016686ac05fe1565794b53c05eac921a0d580c35723f5017f90107d285fa86aee12d30b58e8d57f90d5c90b24a6ac059a49464c3464c742ecb93263b017abc46496a3545abc42c4b5b1b7c43aa57e2846a91e39aa56e21a7aa03372d45abc4d3518d318a2d5be930a93c69e316867f0d53d6036f558c91a2b503d51aa1478b51daa1379a673aec689725a942b714d4e8535aa9d0fe99789524cc808b1b1a4dbe2c47aa6576bf0869eb5f648bb5f8f53544cc347a9aaff788e3425ce276911aab921da6a707a9ab01398b5202d56987aaaf3d18a7a9ab017983251d7a90e48a4c7aaee86ab3690d4bc3d5768d156d517a7690d3b6be0e654d5d5f6ab4c66846aedea2ec999a8cd3d59219abb70a3a2dcbf6abc4a18ab0cd53956d52645ca8e1a2ee12e71da2dcab2dea3868bf0e6b710d6a8b78ea8e162e4bf2f4cd3d45b95651b56033711d4957a1ff1117709628ff1e26fc05aa1926ac0473c259b4144cc49894b53e7a1626a9ac558a72bd1a17d626a878a34d5116b13c8cd73ab4459563546a9fccd5396f1fc6d0f2565ce8957b261a282ad27ac9039ab4f354d1417d6214f53b25e2f528215aaf28c56992a7acb35fa193250a764cf415a5eb84cd92829d92cd7ed04628709933d7aa3428cb78853faaca7a693d0ff4d7a8a76681aec73b27af529a4f5fb4f57b560323))))))
(br 111
(br 132
(k 8 11 0x2025c9d31d0a565bf42351252996f512a2871d3cd72475d2bd176275062ed01598951422e52a46bd43a63abd31682bf276a5ac68e8a5cf5e628273454c5282a52e455942073b1aad4a284344e7634bd16572d135334fd11af5a0828d732f16612a7aaaec73ba68bd1da4d57aab166b91770da5858bd458bf4558af2ad823cc24e3b3b4ad2e3cd1d59af68b1910d3157e558af10abf19aa117a86a54c54b84ac358223b0128a55a54505faa13154ac9)
(br 126
(k 9 14 0x25cab18ac99ed046a8972ae830126e8c8a1bc44e462d06c7378a9014b4315923a5574112550d5a74bc54b1d17e21abf4b8b7919454b4915986ad045dbc54b1310125aa10d63e942d15b894a82a162852d044652e55c74a0a348c956b165847d8d2d28259c6499a8611b41448b15988352bc576474276670111a4c963151325893a48a1a39acc0e74156c8d7ef513da091a15a58a5c404f2b38c8b115a58b2ca08b1354f2b350992cd04466e8da282851b45a084cd2b46d1446bd69a23a64c4cf30a0ab4a2afe869326aa09133ce5a0e6f3a2d6c80962232736a9453d4d5a088092a7acdd2d12b41a6ccd2e32439a84508f1404a13987365a5c74893478f350aad4a264bd2948c9ea810bd4b97f1d0bd4b97ed5598346874123a1ad43a0afc2f4bf11abba1bc62a58c649ac4eec20a1a2ce42b68ac99b8ab19a8d3267b6f1aaa08f58a868a32234c986d8e8b5b2327a9195094586cce46af)
(k 9 14 0x11917a5aa4a8ca5496a8b1318a46b84558875a89ec8e2ab905fa5e3256d1914379c8e4223b210bb90a3b4317656d5a99d045891a6ad15e22dc4757e56d6e9716e5da949ea8a2eeae474bba0ace5af524a47498972495312e57f15a08256a192a62ed263159695b12db1d34495c34b1334b983458c9310d12e54a14b4d98cb489a62d515e534e94b84ead6622e441b454b1d11d2e4e1a18b5296631578c2c9a9ea2ecb317256a2c48d1a859438eabe8a44d1d4c44b8912b5462fd776315a2fd928ea742b46ab251d4b94535646af145568af64976c19996348c568af38576f18a91351485889a5cc146ac6e1046b068aa5aec4b98266850abc91ab5c23544bd1626c9968b3192a59434cd1a52e16244f18eabcb18b53c686274af142c1998f152d66b9232355315a992324d52cd42cd0b378c4e730d098a8daa354668b76aa5cc18c8a52ec5161a6689bc754a0e6a16aabd9223a98c344c5c2c515e4ea62f5060ae50e1cd5ed55f8e119a57b542e5aaab0e166859ae4cd6ac66723d446ab2a547423b372ad4a66b24508c9ab8b0a7aa53053132b56422e46ab0417668973631eaafa1d0410ead1aaaf99afe2a454b9145a08a6ae62aa50b31925f9674557b5412e59d1446c555a2b5aa15abb2e45bb454b1d1562356e2828ea944d54d52a2a8d5d8a0a64276671d5f859a66bf6abd5e301)))
(br 105
(br 121
(k 8 11 0xd58c8d5808d592858bf5014a92d2028d09339d04d556abc8a8a1315fb1d23a2bdaa10e46b5642145254e649abc98a1e2ab918a314449825792ed580860c643eab44b982d11194b976234d560a845292960b15fa28258cf4b92b4c512d3e8875c89aa258a162952e43fb167b4b8abfc28512254a160855b05da2ac60a62952e57a3056a0a17e94576a34949732f23276ac4689725254f50c754a2824cd773117621d56c16292d1133314144cc43fe663143e9d221d8a8d2c6973d0b93acae2b09)
(br 81
(k 7 11 0x1facf7fab4455721fc50b3d1f7fce42f66a314bda08b9212bd7384d57a62bfd094682262ab90b98a982ff6ac047e8b980c8c0d580ae48e8d55cabc809aa60939098a1e02d55c98a224a5304cf56bfca7330b34555e2c66acb48095b155c91122a608b15ace48fb55fefb)
(br 51
(k 8 12 0xf112b5cc55414bc4e56653b545e8c52f57218ae98e82354eb90b39d8b3a2abdab0116a25d8a5351556826f15568bb62a5d8215a4ed3362a5daaff0b9316222943454a62a5c1da972e676b36084ae3aa574c247f9a2177130fa62bfd5a0ab9cd5a9727a8c95a5058abb528bb24c359f64ed155357695162d157891bc4d52443c626314d59da945292364abd4e48c356024053dab8122a53991d409634517a589224c92a5251952bc457844b254ad5b7ced66fd)
(k 9 15 0x2945c94abb0d68aabc1fac94053943acc929da3fe2a122c11fe48972ad869450b3a2a4486c2467a2aff0ad418fe53a94af7eac410a4e922b314256a95fa07f48acca574c74748a76a8509aa7495aaf0bb2569ed35faa75293b1aa2461225292da5fb4f28a84a261bc4094a588a56a9fe773d1225dafcad598529fc770bb41afc5f8b9244feb36090d1699ea4afd09d1e2a57495b1d67d5c2eca725dfa16653bf5aa29c972ee1a78860c341fc976099efd488f104a54262aec3267ab33f92e224ad2928cb55293c54efd5286ace4ad0b329d228e8c15d93324c67a2aa756c3572166509cc4a92e598b339b046892a2cd8a528a139ca4284b15d99274859aec59b25830d1155392b475d22ecb360ae6132f09c9fb6fa787ea9c789aa7f087609aa1fca7166877e8a7166879cdbe762fc405aa7ea9c879992b182ac87eb569a14e3f90efd2d28cc24989455363339b7cec355e214af17e8e9356421fcaf1aa2cdfb6f9cd3c53860c34529fefd5d886bc4539fefd18b09649250e92b55e304e95ccd45c91557b560203face1a6a8878aae48aabe734b0cf5f90e4347ec4c87538fd10ed53a55f33b58bf0a55d852d2d667f29e5e435090b39aa4a7690962a64599624e9da6285cc754ae9046a9e1a7f877578af5994a67ab42ecab2e61a435fe192ab84b042ac3b9febb60856bfd9e27691598b3578629667f12b39abc359667498a3a5e2a752bf6ae53))))
(br 153
(br 87
(br 138
(k 7 12 0x1726a997012030d15a1f5e6194d5435962b4b73cc669e62f4c1344e686a3c3565679a3acb96a5c868ff68a563d451b463a1fe953d4e92e5e63fd0d242a0b555ab511d749aa5052b11aa0c76864ac46c744351a6ac0596bf109608a31ac7d7e9aa2b4d118301479d2e7)
(k 9 17 0x14116a7a9014351b4b21a3d4b53a63a192469eb41475fb371d20e68d28b417eafc749357eb9c4349bc756a3a4a0bf48eb2d7e23aa0bf48ec34a0bd5934d06892abd15ac91761a2735e9928f7e847af4952d5d223a58bf4b55b90d26b012034105aa06131d658809457e8b17ab247a96b4111a8ecb41f48fa287ed157b19799013d4a2c6443439b351e3b10139af5aa19a76b2c80a1aad0ed6595a2f5d223acb86cd4798f35e9da32e1a9523a32ce93ce1286ad411ec97989921a8d65bd48588f3cccb7a8ad1ea65b251d868bd32c6590cf380b56d215a68a022dccb869d4a09094050d469629509ebce1232e1ab52821928f7e8c97991d50596f51fa15a51596c92fe021f51d868479cd0d202cb7ab569a971aa0e6d55087aa8418c737aab4cb08f39b55923fc6a996f51d2a69ab0119a2c59250bf66e17a64bf4d53a458a3a6abcc568730e6d550adc31830ab51d324465aaa10d58c8fd355930123ad139a3c7990111980b54aba9b1d42ce6cb4b84057ae93549e8e9284ba2eccd44bf5cea512b1e6978483cd2a3251f091cf015e909768f3224a0b2c3b8c947aec15a5fd265a9ba32254a51a21e68d8cd168212b4a94345739cdfa2b4bd2be19265b8a9a8d0c95e8bb11e4ed96c91d2516731919629afd1b351c2385010535fa32bb4691958a5444d1a64ad61a0a112ba2c64e6fd0a19c9192fcff1425fd14e7012022fc8f64c35aac1172668cb7a89e8bda6ceca0a7aa6bd5aa1013267a6b1458c9453567a7d1199d9417a919a2a85fa202fd32cb12c62c33b80b561b23))
(br 75
(k 9 18 0x6ac04a0ab2ab8ad52c7421ab5658d12b56ecd1196595a4560218256b2e1ae10a4a6e7d435965a97ef50e9a199a525c223cd512af1988f1355ea1ab458c85b97a629416a851af4c52ecb752c742b4c58ea2ae1051b558a5d97ef51460f18e9aaad3456ecd8085dbd4589aacd0c52edea1c656b05c266a8e1a4545e94b4525a3163ae3232315c6e11470d18245452cb45e96e60d151e28e1a4b1465a8a29c686a8d825f871d045091d68d156e7384d8c9e8c116e3051f678c87ea9cc50e6b723a648e68f23acb11d65b8e122f456aecc1314719768f23a6691d52923628319c6856aadc2b5ea529aa2953a84982cb8085897a60c652d3c48095a8e8e1474d6474d571adc0e6c95a8fd19a7956b2e1b3b07099b010c571c250b0bf2b4e618b0971a3466b556e10d56bd4528c9848ad15ae380d042b4e70b2022b59a11980ab5ead5659391c6f31aa6297a425830110d70880b2cc5355eaad51a1c1e2fd648a2c659e1ea78ab4c13f5762f47aa127eb24608ad96b3c435825688c9e271325fa3f5eabb4785dc24fd4348689d514a58ebc56f130e9568e9788c13f5763a47e8c54c5aac91fa4c5aa74bc54e0e32748b6ab248e962cf182bb478631fa22deac912d9e92d98aede60f54756a3ca12404ad60d0c608c128698ad682304d596b8d46ff)
(br 81
(k 8 14 0x1328ea4698901529dc4697271adc8c96a78b3c86a6270b0480a1a3f4d53d447d245e96e23d83458c8fd3550d2828e9ab3126235583190b74499e60cdc2f8ef235085c9c64c471a8b1939c242f4b1474ef0d5a85e94a0debd5c945294d566c048a99e5299afd02f8debd5c8a2c7491cd59a2b5c30d0b94494a162b92f99ef57882b51966bf43047752852c741cd1e37b5573011722eccd23a66a3d4a60961344e38ac25cf630f384a023048aa1a8c9a256ad49c85ec54a556bc616314b51fa435c27ac8c5e98a56c544256a4258a892023155aa510d70a12c1468284f180ac6cd232868f180cc45cbd5aa2b4fd4246a97a182d55cc05ce8719e23471b558238c2e4ce868d55055a8ed0d6a17a5d97226ea54555a5316a5e97256d0de2ff)
(k 9 15 0x2762950ecb15a464f1678ad3cd6a1ab193c479c8d721e723202e7628ff3d48691219b013c54aad19e48cf152bf4276f59191229666c04569eaf152b5592a70ad6a8ad7ea1a23b45294d58c886c74f32b56a21a80a9cb911d44943529136aab5e2b722a7a8993061a1ea86ac5fa1ccf1455aa215152b6a6bc46791aa903a5e2cf4e8659d2b933d52751d2454cf7e9156aa463a44cff3843850a549e31d48c8e95750c877a88694d437fc54708b93fce1468ff58b055a112ad21acb15a4ab04278e67a9e2d51fe9187360886bfd9efd648c115b1525e659153056e37276355fe2244695b15192c10c150b54e75780afc0a17abfde639c11aad71a2c9323c5f96e2e51e731e25fbfe2a1dc4d5e28f078a3cbd5696e791fe7a8bd3d4fd8c8a76488aa3aad3f5e27399c2656a2dc5ba65e2264fd5f8fd649ce8b16a3f51a738b7508bf39d3309448ad3f422e96a72dc569fae75287eafc7e8ad5fa4c2b4f53f632648fd78a3d9e0eea11fac939c2648d508b9384b156afc2125ca34ed508fd64a3d82bb))))
(br 93
(br 165
(k 9 15 0x5c9fcada850d142b709917b1533de26495b33c7eb051546a3c8687ec2488a4ae13d51e256344c596c247ea4af55ba0c1fc9723c9633492a42f51e27ed3d1622ae1202869fa434b90b745bc62a63b191538582132bf16eb50fe47a2427ab55ba5c4a5fa5ba9414c96c18491514a3b50d60c24235ea2b54a1fc8f8abc4709ea38612454c18698d5f4314a39d824352d6688c856a5e1b2d3c5c24949483fa964a790a57ecb5ea25221b3580d3c5ca3286862942beaac52ae460c366a284ab23c52ae4709828ac365b630fe25a9aa35a2295724d47e9dac1509ce121e49e9fb0911e528a6a359e4bcb4c17fa8c418fd304fe2bc70972c1ab8731fa609fca61fa609fe861827f25e5e0709ea992c61a40a5c1e281669726f25a849fc73884ad47abc4fe73518ad4f50d3d43f50238497c257a42563191ea7e9194f4f518ae143612c91722b5c21a4b166892a64b17abc51eb3232569724b525235c2808a08ab9aa5250447a365af57e87d2cc3f4bd5585aaac3b91eb946cd4a28b55ccbc598a5285562b6972cd1f2d14f7aa7b298488a8f545563290c5285323f462c55192d51b351194798a50cb5fef3)
(k 9 16 0x4b484941909fa9c9e63ce5b4f182849457e93921b1115efd7883d56e88c24fda08b723cab11d2cc88b8d1e16a52c256e97968c115e33bf5cf3b0669eb4344dfa444a184c95aafadbd4a1a17151e623a7aca41a2af8e8af7aaae8689bf6824051510d598558b394a1aafa1bf5ce4ad3b3fc3d5663f43ebd52e3f54b130ad7a892ab54a1ea52a8c6694ab712e5991d4952152ab4399fe89e1e8a11ee3256859ccff8a9e40937ecd4a2a6a2ddea970ad3d5faa521a7a8ad5f8752dd2f15a19411ea97296262651124a8e9cefd0734c87d49ab566af7890d3cc7e89ebf50d59862c450d71ced2b2570b23a12a3248150bf4ad264569ea3d5928f5985baac7ea0d4a14252a0c86afc769fa86aad820a54a98afd166294b2ad14256a1a3b4fd4352a4f46f629ea8f08d86a16475eab73cd2f1396d5c808f508d71cc6124bd2b495fa3d4294c12f479b366a53444bce3a534f37ac24a29fe5f85b91e958a123e6b5b3045ba6a92a56a555bf45f8b91eaab23a5ca127a96a5fb8e8715a0814ae380a1b152222e50d97c24183431832ba288499b3586bf5ce0c12ce76306574514a669da7ac848693b5b9e64adfa4365f098c8cd21b1124a4050b97a8c9590d97a4aad25e2964a42e62b716a5692f4959a50deb212de8085cc3451b3617392de4747a99b35ad82c5ea66d0d9e4953b5994326ae724a19e6a8352bf4515310bd234e68f9588b23c671c27aa5c2b54a23d72708dc3f66a2c64aafa1c55e2444b70c12ccde18ac10ad8ea9556f321b2f0bda6a4a223099892f86cec858c1344b92b53112ec53391533c7f9c2831cc88982e3478e12947314a41d14e35bcae5b63))
(br 87
(br 165
(k 9 15 0x12d1cf150d596a7292c2c535254e616b71ce335e22b59213519b2580bc50952880993096090127223e02ab8a8808f564c249ca5623e53ad4f156a031531d0c08aa3596ad0d565b261a21a192f57888d5cab4c10f17ab546a8ab21a8d3562acb80c8c9a868cd62a3a511968c11aa5e91b150ed608b92165a91a73a262a759c846c551f05f8a85f6084792d4b0b568cd1aa2f4d578c8c2359aa517a6ab04559e24945ebc45eaae826a8cd304cb468bd73c5602a32221cebd0d5868334cb1543519859d67221c4794a1a5394395c6ac7c2f51e121a188f9c92d0e39c2d5a19a8121a8a9ea9915a65a949a8e78a9e2bd1424b85fd162a10e4795a7ab35e2d580885c94f50975eb0415d0ead16a869eacb24a4957a4959a4954a24b0b7aa3c3d50e4b8f51eaf147b5592b327a27aeda284456b3d8a85ac564a464950c988ab4e9968c925a8aab496a224b44092a448fb3d848b31f4b98aad4808c92d6122047da662acd2224b5358487da3cb92ae2abda083ed5b45334f50f595897224c19ac24183194a82b91f1156942749eb2d1233e8ad7d8f5255561647d3edfe3ec3ed232994e8b1f6735c87495a7acb51f15468ed3d495a530914e2d4ab4a8fb4788f5cc55624851526a9e9ea32497a299a8ac05aaf3)
(k 9 15 0x5987f60c043ece79aa6e446475b2769b8569a34191dbc2f4fb2fd12598f32de46a91929b9ce7d8e714139bed4a465414dc40bed6691b34a1859d0daa494fd12a91966d53386a9cc2b59266a246a8737ea4aa50d59ba4a444d59aacd1e20285d0c3f54a59cdd2506aa454f235184bc04446b737495235bbc46a9237e839cc93edfab33043f63323b7847a5e17391661ad0b48d6e19afb4dc29ad580c8d46068b34d578c2c3a4ad8e9ea2959a6ac06861f74379c84172d5359d215a737d9661a2bd42c95a4a7ea9495a16c124c92a32868652b5f6b347891bf50b5b82b6b659c8d460c17d8d559d3de72d13551433466bccb780d06b6146fb5245996e47d066e12639ca2bece6670e6b717a6690b17af10d1a299ae717a66bece68f958bf2d415b35469623a4ad8ea4c7a91d688893d48eb44ad5a8912b57f4110b19aa751bec338d19a8d685886a452b4954e1fa56afca085aa8cad8eb4526f1a1c549aa4a2d4a59e89ac2521468a5305624ad216a8f315a79bd464a0227ab58e864cf501668f37ac2415aa5354f54b956153435fbf43552e1a27ac74f3558ad1aa56c757f15a084a9a2509133cd824ae2aab1668aafc859265988b10e263a4a179a5e5a454a09aab30b58e9921a31d3254a4ae2aab0931fd660fe4acad47527438aafc1655a689d23d5664551326ab323a6aa1673478859cc689ad6e9778824dfb352d244c7347a5c96a424860284866a4c959cdfaa51d26a93926a96a730d406c65190142ce6b32121cdfac128a66c55cf57))
(br 81
(k 9 15 0x3fc7f9ea42cf53fc7fb056b1523a4f43fe7b1d5ac2480a2a4551d17b0184b9c569494c51538c508de1dd564bd6de62728e9cd6385cb425b0d5692f4d6020f28ac345e859c754a7a99a39d730119e8abfe86135a1d8c2e5ea8e9e49aa3a2ce729d0cf2963f2d85bc47ea6e21b159790d0c52e4cd449a3151ce8ca1b09053a3458bc59efd9a8559aa7a9fe4bd1119ad586a5d0b1a27ab3e5a42c6abfcf519a6abc4305ff1519efd052bfdaa8591142c8d67cb44566a4b897a4b1512f2112e6094b2d8582c66a92aac7fc547fc847a8a6a35ff2d67d8d5a305151830d22b0b119598b3789438a859bc4224ad346c7157d858acc6a963158688b7eb343b4c54b525454ad19e60c6616e112e224b92b62a2d4bd15a8d23256ac59e4344a97256c5582ff9c8cd314bd0de509ceb9166282ab354a6a2aff3858a354f11ab155c9e411a43c5455a958a10f153548a9e2a55ca2c5994a7e8b978a7422a9aa3490b55fec10e79791908d609724357ae79ac26020d5598be971dc96a82469aa871a22f51e16b09748b530542284506123548ad05eaab2127fad58a334f52844e9aab5598c538492a027e8d52c62acd7d9fc315fa708d545572455fe1feb584a9de74b)
(k 8 12 0x32612a70ff8a9eacf0a51d3095e9cc42592193095e98210b3f54ac12f43fdfab167a0c445015e98a8a880bf52d6684a5924ebf4569aa1fd0b64cb5ea2f5012327ab2612b30fd1faf5ad8fd4259e4b41672d7aab53985adc7ea023f50d1ab01669394350170859b24a0a5615654966d51564b5674164bf4559662b5164ec05ea0b529682830577a93d80ace12cb0d190a2a7e8d52f4b3809194f42f6332d455c23a45ea9dfe4b465c546584b598a74593a32c659aab396bf5ea025af51eab0ab2dc9ead4e6cb04795c9615694d050eb30f56484b5ea9e12f3))))))))))
(br 115
(br 141
(br 132
(k 9 16 0x3249ab04ed0a744af45e982951314f5da304c97e93d8ea9476a1a2bca316ad34fa1e26252a9cbf64d2c7e9da28d7a3256a2e4a09a2989223a4d18eaf450b254a2d4c909d7eafdf20a1aabb42feaafd0a1255fa4f5da9f17ec9609cc28d7a2f48eaaab53685ec751232414e817491d5caf4d15290d324d17c8bd142ed60a147e8b97697a2d4bd4481c692a28266deaf9ceaa4954342a840e66550bb410a4ca84e6b5050c9439cc5fa7693b25e9d9ccaf86a55f213d9aa247c9315566aa107d3f93e18d5e234bf39a543b95ebd0fa1de861d49ea3572ed6084f5254aaf4a49418ca7a2324653da0a548a232a164bf41de6255632255219ebb452512243555c83b9c74950c754abb093578c9538d12caaaae45da544655e2bd76a13d91d27a92aed12192588954ca7c144bd0e69944aee620bb90a628910298a541929957871a6576a103aa7e6a8eb454a2ec98c341fa4c8a738aee629523ad17cb345f97a1263446097e68d56666b1a2255825f84aa659a5319ae34f85a97b3d8e93f0e3b181c6513ead4e2a72fc49531af8bf4650d4f65e27c7f19e3e19a719fa557715)
(br 127
(k 9 14 0x4448ccd46a85d94f116299b3d055a267aa494129cd1156b5aac74668a76498a4ac3154ec92e8c944bf488a3a344b529c2fa5a9913e5d8ab8eba58a0895dba57a18a5a9729f27a5ea3aa70a5bc51639afdaa2a47314ebd13e5854e1cd1d54b144c899628a712b3338aedfb3117a4d4d590868aacbd8e85c95b2d2622f6ab1d789414ac9ad24a0cf4a0c65317ea945ea5a0734f976c5356220e61467db78c5254a99a6519f5774104fcc52b3984fcc577337eb045f95a142b5176a4ab4d18e8324bf8e89f56d54649763c4bb56d241c52a44839a557f317e8539555795347d7608fce4e35552546ad14e474a9d555ed16682145a9cc9d4f9335d8bb668bb56cd42ca39cae5213238aee62fd085aaa522d4d155c758af905e99a98a24519f57617a5acc49e93313f53989f57e19a5e97f5504cb04bf988bf3367a9f08d2f4a6234bd449535fa32282ab2c62d622992f67abb4a827a505127f4c8995a86353aec5591119b414ca7d8a2833d283491825ea3c9e8c124692c50bb28c8b53838c4e6642c87a096b5509f29ce216aa343c7d5a11e53b342ad7a9109eaf51f1d0999ea3a2659a9f0d34f9562aa5aabd2624d1345ab5a315)
(br 124
(k 8 16 0x26427d8a5dbf4768a4a4ac9314bb7ecec555491925dc95fa1922ed5b252d4ed8685f9825da5492a8476b445a9db0da2abc0a299475215daa15d9922757e21abb5688aab5a20855098a56aec5095a62851c55a2ab5282fd3a5ac345f9c6a10c92eeaaa4ab42aeb2a4851ad4adaab455f1d15a10a52c74ad628c54750d0faad648ad15ac113a8e95a2b50ec5558c507d629a256a2d6e03d9f6af1d43448945504fb155f95309aa66ad8a8ad7693586d7c8e8f1868ad515418ad5d5f130429336116a89868a32bc0e24ca35fa2d49986aed2a133412c24cad44f89f4cadca70ea10ab54f885538fd43532bb6288b1269f13b8687789a9c86a820e231a9c9378abc18d4e459322bd26bb2525251f8a8b586a8d5a1327327caf14e57c4c4c913538632656e15a7d5548f5787d4dd1f51c55a2cd)
(k 9 15 0x98b5489c94989332d4d19a93192b341a331ab8bd2d449cfc99a96ab1d0bd7487197e7d12abd0b59f8bd9bab62a17aad7685ac4448ceaed5c8c535451af41d5461d53e5dbb41829f43868cb4ed4c84a912bb5ea96624b49a8a34acc492a32122a31329f2ee62ed1194a89496355569a225258e82996281f5a24aa8cbb1464ca7e6315669490730d188abe6e17c68abe7f5527e8ad5caba7f290735b976494aab44e957892ab4456aad151af63b0b0399e3375786a875889e2b53b57266862a445b94631576cd0bb5c8c5276d54890e1aab1324bb28d9a1726486d48b545c86d48b144c9aacdbca9c4388793ed55c850912d513e2f5769966ad42f4992559b25027ce69cb55725dbb6622c414e9197c4c29cad6a8a75e845ab562cd8ac34a0a86a4839976c53a67a14e5db264a0e6c12ecc98c89513ec112a53af4879224fb14718e34fcdc2853e5e84fd050f62a1e620ad5e8a764c8c2b57a285925da94648530e6e35db042854a4acc9608a515a5094f23548c912a4f8a10fa9539b05760fabf29c1f582952223b48b1f5821f4ed48ab62b45578e914191a2b5522b491763557e5e8a929d8b3122a3b54191a92508bd74856bc64aaf0a491576648a4ceca094eab62898c94a75ea963a095358873251e21d4262d043254e324952b4890ba71a855e10ead475473f23a8c8952b4c59482454e7d1768ea245da544c90e3eab4538514f976c5a0c5456946282c55b895282ad119aaac2a157822d933f53c8c5894613eb128d4e146a75b8b1234990ce17d33630ed50846912bd2654e715dcc59afd))))
(br 135
(br 91
(k 8 14 0x283153e59a9d8a53e6122565742ec6731638591f23f3f25a948a592c26a63547e99a628cd6acfc629fa6acc4c10ed475d2153317e9e22328b3b5aa3c4d590a9676830ed2193b276738f8a5a9e7385acc3159a356624ed5b8e8a0ae45c4ea5ea82295a31d7491d888431554f531a08989d69e577e87317a9b2bc4e9324db364b230862bcc6129668e9354ed5c9ce563142951647cec629524253224b0b529cc294e6b90d55c91eaf29ccc20c3569e8b2b886d5c4a64a969ab4f1d222daa1e2d121a8b9cd6c86292a0ba5252b7398f92924af13566713)
(br 71
(k 7 10 0x34c16e2684d4c4d8735c8b9698af34e26355253f59b2b0b92bce63050959d2c3f47315a60972874f8f944c9ac7425ccd7ea4b0957ccc4b8c97c861599012629ec25393b582465312cd011330d3b5aa18b3109d8ea94c12cdd234c1cd5e294af699fc57ccdfb3b)
(k 9 15 0x2bd131d2268ec54528559e222dc7414cc949fa2a98c442f4c52ed0618aab435a62f4c515ebb71bf42be26262bd2ed0614aab434b969ba44e90934d135597222caf15ebb71b04334b95d831506a52e43a4c19daec5a9fa4c91334dd29b3f8182839d8e334d367f22a599cd3e454c11c68b1c64494a44e2a38d827f0d552a2a7357d5c22ca51cc426a62b4fd9d8854e58287558730df4f07f7eced7610939a1d660e3459264a50d43ab43049991a5621299306a725256a9c44126ad78856c75097182559af119ae33e88759a1afd116499723052a24d66d5578475d2b929e2b43fa957a0fecd425329daec71874ad4b9849a6354b960a7c5c85298235662b93b862a2cd31a671b050eab0f156982255aa4949d892a54b9a0b54fa474b93c4d574abed62b4b92cc69a6c9d8b94d9fc4c65623ae919259bf4c19da7c4492a59894a2238e4a7d434b34c83261a71a2d5a12a719727f22d821672d484a9a4292d05110a59dc742657a3052b2974abeae5316a5c8e33551d16a60c24569fa6ab344e9e22b5ab3b222609d26aae53e3f47e982335aa950ea43ab460ae438cc6354e644478a5264bf5367d0735e9825cba55e54c9c8ed9e9631aad3a0aa7230b928292af63a495292e4e384cfc749fa6a8c11e2e91e2fd354868fced6667078b353e34d366097a2aaad111569a27d3a43b58266a843a57a3f449c959af11d2a5a470d17a0b2f16691d30489b3542d557866a845799aad43466a66f10ad8e8fd66850bf612e35d87e9aaa517b1d0b647da7132163a6261da929fb291fa9ac3697095990d3b4c10851d4bd2963a4752976ba4296b348ddb11266504ed598a09f443a52ed57b55727b)))
(br 105
(k 9 15 0x11d262344c58ec4495897a966217b311365d94f3b14a1dabd57c8e324c6223145698abd15a285766297b2b8ebf4579723143c52e8aab46498afd1fabd17226c8f25d7ad58e86aabc6289b4957b1d17a485aab991892af4888bd4dc74888e98e97a6aae63f0107e9aabd2431d06ad3cf651546af16a29dd297ae6470d0e64452517b152024bd1164d2d3611f2511d52ba476b0677090c92cd5a3a4d59085ab242ccc2325e253d2ead9681ec978ea534f16698ced2f9c92f24697ab62a2569c91f25444629da2ae2ac17c8285dac12d4305255ea1ac984c4c4556a4651d4344756a11ed15ec555a23a26e2abd23a86868af62aad25a2f4bb2b62a9997884a332d18a156bd6889723d2f56c558213747e2aad21a2ed726888fc555ab509e95b154b53227d6a13e56c55a2c58882e4ad5ac4426e3e899019dc8447d5a4651d5ebc45697a17b1d80ccc4c49cc356a50499af55a294ad27d8b156a9154744c97b2f21227e609774117a64c26333b13d5d98a23cc5568c58eccdfaff)
(br 93
(k 9 14 0x11d15acd0f14a69e978af53e660f1b1c74b1b34a2a3aaf8abf45e9fa2be2a294ab14a748bd2955af117a295fa294a113f5e9f55ae31433a43ba955ab98ec045698a718ad579731114a668bd24a8e8b095b2530676a51338eae602485154b61a2235319a5e8cd2f67f430bd334a5928a55b98214b1d74ceca9a96999ce131f10925ab98892514a4fd315cba49fc463a1d2c50ad305daaf25a4c61a27eb54ce3a4fd31305dab915acd12a3b4e93057309b892d33466bc44c59b0d4c892c244a98a12b09748929d29539d150d11d569d2f15e88aab46295ab912b0904cacd7a0f6b322a9356abc5b84ac564a56b36530b0e9418e90fa989d253518fd484569d2425637ec6676232ad23ae916a4f52d62c448ea22fd9584b5d35338c968f9454c1a5a8e3e54c54d32930a75e89708aab4de532525ea9e96a314645888bf49e87d3146f9fa83154c82662b3f53b8e5e4548ea2aad0b928447de280ab63a2020cea0cf50162a642f67a29e3ead8acbc2629513ec5292aaa3ead8ab0447d7a314a512e44af63ae92620d63e833d058b3d12a45983318abf666ff)
(br 87
(br 153
(k 8 11 0x24aed1236ac042b5da15a64c95f31324a6a8bd7485eba5f62f49da8ad58094528b290e73b051a869e9d8fb2843eac68b237ec640e95eda54a919257c88d1fa754ec224731aa9780af66b1d0d13a8954f8f94a4d55692b3e474c2c5e8e96893958582fb4068a4ac85ab45e88f42cfb56ce626282ad3446ac04e98e81c43ab459a5eab4272bd68a0223d550ea4697b3956b04a48cd9ebf4a08bf2f602d57fc548c8c13f5250e98aa46aa4959224abd0ff5ec56023f4514ff5eba63b09)
(k 9 14 0x1210d18ca3a908e38a921455f73725b0b1d26a8d53a63a888689f71918311968cd07360b56421f43e94f19445fa16e47cde2b2b10d28b1108ca1b455e8a766bf44559a2f66f395190142c5a9ab1115a19a9b3e942fd5bc8c90a3a8a9219d9394947187b569a32d133211a284856b0547290ad34492acc458e6c1969451d268c762b3785886c25150d54461b2d22a4448ac365aad212908d521aad968f192b2496a4a56c2d5925eace1a495f28ace494a72968569d32db49214e5f28ac76264b4e911252bc48892d1d22f5aaf18ec0447622f90e688bf4344f98983ed15c611d6899a9318ec617a66c9474ad466a3ad139c565757057888cd8a9fe19b15958173111aa88c8492bc69f0d9182032552856cb480c95828aa8c4852910e9497b25a2a12b3222435e32385d2ca2a2a48519147152871d7f9011aa7e8ab8ec443543ebf63a3fca1c7622931297e8fd8ea2ae3958929257dc542b68a8ec440ae53d155a5553d2c3258a941102fb3b4514f6519292f4c96aa9c45b8e32fd2761e271ab4fd15a7ea4abd16e574ea29c7d5eb563b01919554742847d4db547d85c9aa7baac44218f7431da3d8fb1923dc45435684a95a5cd0daa9317a3c51d4555a17a45cb515609aae305eba4454ea3c50e3dab4445154856a76b568a202c13a61217aad3a419d6a76b563ab3121768ad4053996929344bd8e99a1ab193a48eb44334ca719aaad8aa8e173f))
(br 81
(k 9 13 0x4887d2d67f0b34445523b1878a1a80c8e5a4050b9faf47e860a6afb8a8d5304bd8584ab048fa2abd80a949182d67e9b14329858b56889b434136d59187399c0438d5a688ad494e952874cfd370b5ec7422b1f4756a28294ccc3a5db0b0a0a1cb58a95576c7d822330b1418f92585c043a6171d5ec241d67216a6acb622087262b588cb49c8912627596bb499a5211f335ec761623e13985cc65a25e74cb45290b338eaf448cfa2428fa1cbd0ea5ec7666d58084b6168facc3561697cc4968f15ec8e1a12f80af45563eed47612b925e8f8b93549c89aa82ad6ac55f6247630fa2f4ad7dcfca7923b1858b54e39fc65fa47ca794e4f88756c8e1a23b1f849631dc4a63ad112978ab43c515435224348928499ae63a4648aca55ad524652a2a4ce3a4555b25246988d12e5da4c61a112d103457b311aafb9fa6cad8ace616cd2664cca5969214767e15b151431d14a7c89f85145ab62ab12e59a1d30b46485a671d2322d485c2447cce3aa505a94e99ce4e24748eb54fa4cd3f08f99ce44d94b4fd4f2f8092a4fcfb2029cccd5b155e9092225c84ac05195e91f4651156cb416b2d5c850c8602d53f41575ec0666405121329f0e35ec052a0539bc2d1f07da49398f85ece6ab3356c5582ff)
(k 9 14 0x1e26a932b78592671880adc3f4d52457e274c52943aa6c80ced6f1d038993197e89bbf48cc2d6ecd918d12d47f9194559aad23ac522a85a1215b157fb041aab10fb8a9137cab59a0f989a3aad11d80b5429632fd6482b5f31362a9c2b4569e255d1d8ab541c6ad8ab06261dac13f612354fd2631d1576a84c555488b13ed5dfa97c55febf08cb349dc75fa0d59da96021327323a33494c769e53858344ad8ad5d090d148a3a3155af989ade668b17a4b5aa42d6e25f155292312f15ab791c344356f0b669fe42c80cbe124245ec744a4bd8e91566a1217a637fcbc334ff629235e9ecab10b8e8e93052f84acc4191d7186a9a25e8fd71c74cd918e316a5ea6c4d8a7b56522d57b1d09b5ec248c95a62b3616b79f88ab34ff0ad6491d62bf41ff1562b5485873849157fb04404d523a84bf59215aff1ff1d0ad7c9d3136283fe3a8c8ff8aab47fb549da2a3163a84bf59a22a8ebfc3da947eb348ec257aa722a456022f6161cc6298ca52f63a42d9a23c4895a334c5949298ebe62623ce384ade6697)))))))
(br 91
(br 135
(br 153
(br 77
(k 9 15 0xed3f44c5fa859f32d27a2f6631d07e8975e91f6690c53409093f44069a7e9d32d4748ec953a23ad1101a6a4a23dfa425d2bd0e13e6023e91e1db255363ecd39d4c66875214a58e860a95da17b392028fd34e923a9891952460cc4f2f38aae479925455318592d454e11fb317c87cd34e10d14c5fabd112529f227aa69f4a14c4b5d552ef38ecdc464d14b82c4f93eb347697abf1822c4e1568ed2f5a297aa83ea3aa524abd132a6a4acd0a53ebf6621d5151fa768d12063aa509d3aafc4e94a7974852c743997e60bf42b8f652857609f2ed50ca4a69314e4509722d67a2d6634d0ea52ba63a284e917a4c4ea7cd54a57e8fd0a58eba62a334e113a66ca4262b55fc764af107eaf53b4c4e19194f212495c2274ed2f583530a69f57a3044e92ebd5f943651254eac65216a2d4a6cd226c17c8b50e64b8975e9f4928752f4b5a6afe3b0d)
(k 9 15 0x13721a2c7b0e1438ad26e869aaa11428f5798ca6870be51d628989b43f6828929a799faa518a7092d66be4314a17e8b52869a79c74ee2953126ecd0e24ea9a3ce6f1d4787ec744069ae15f9cc35484ca55e19a98a130b19a70a6284ca45698a3b542284c53b91ef939cac3b4b93c4d516b5e9c31d15aa0a92a7ca4f63b4d51db411e26abe43a8c570c745698a2b4c5354e22fd3b294585f8ef552534956c9491b3c4d5a0d7cc71312e458f6578384ee9f075579c2970869aaa1579ec294b93869e384b9296764355e8b21823e2ab953c53e52af23a7ea2a2e4a58ca2de62353b11579d0484834a5c7b296caa09193c50d4c5ab2919a49466d36130b22a3ce624f69a14278d342c8593a9e731a7878a1b3b26ef3adc74a784892ecd143092891d26329798c522532294c521a8eab5c2f939b2c2a4a51aa911095ca74f64249ba526a9e2a518a529aab93851619c314d5489c2314d55c8b9354f152a2c2d93a8f9d86aa52912748b23e261aa7cb344ed1d6aa2a9119a2b5c23b515314d55ca7c70879a365aa925a70a6411696d34f346845b456a22cf2a520217b015c90125292bc59a294f9112810b28fbc63a354c533462a943ce3ab9989c29d18a5a932534f94e88d2d54b09398790e1629153e5aa910d1668d1315f2315822127344a643e47b9688a9aab945aa419af13855a224c138498be58a1ecc11da65315729d1373c56a42cf9354ad22a6aae4f222a96a62849cd1aa5439010f38aa44a09f29919a9d13756a94488609f25947b5456a6e3b5155c9013061a276cb2e480ab5aa8d15a68ad55e53))
(br 93
(k 8 13 0x1291cc9fa9a3858252cec334235531d449250a53ca4499096c7e3a8d56846892c251249484a34eeab6290d4b51d256ed109384ed959dc3b508eb125344ed8e9c2a11d63ad1d968f93ad0ba0a7679132314ed50c251e3350927ea698252cec8a91d2832552862942a59686293250be453542a5849cd075314b848ad315c256e3a22c4f531ab9314f69e770cd3b4c538a3c3995e3b8d8d113252b144591e8a94f7c8ab5293b4bab47e9da3e4972963aa194bcc3451b9c8799fb5b53c7e8e92848f76d4c7e9f22b43b8f6a123ddb1b3c682224971e286a2c84a1a76a3c3f50d76a0e764b5392375705e9c2f138cfc0f6a18d8a178a1b4f0ab9ea5a3a48f16aa1314859cd4c1f5164787d295073b8e84c92e3a54aad07d4bb143b54aa10a17691525d5a2449928497629c420d8a106a55687b50b7e5313)
(br 133
(k 8 14 0x12d4ac4da9e95cc44a525a09151a22f62218a7d2d69b1d0a54559a275d7259b8ed18acd3ac948ea23d7b1d9c901202cd17a8e90166ab4849da6aa2a52ae4a11d684b148a92552b465b531aa0739b8ad7894a7513652ca49b839a9439a6ea6b1af63a17a6898b2d17a62ca61229a5365b3729a8086520473928f91f55a3e47d6890962d4c96a5692a636366a0c22b490a62f536a5c95d622b55404a98d580c959a53c356b72d22226ccda7c966219a5a89f62a04d52722e34f9894f9f9d44b853dbeb9282ad344f6294d53c5064949d2e4f14daf63b2324a7699a848f14d8328fa76b344298b094b8455255e98a6acc4494ed3a925949255ec741e498cb51ba08809e64a495dacd2a6a7a97093988ea2b41424a58a126c8f9bc95d6b3)
(br 143
(k 9 15 0x1ec831669b08311256906875287b2e4e121d4211256a1d3a2b69dc4c8493a3858296d4d3643166355063b48d0ed66a753644cd5344ed1669f1061da839d88343a948990e9d0f1898f19185c93a4959a791be66a2a8d3c4335e2b5a9a6c861ec1e50eb38d99c2ad09166cda990d182ed08f27ced59b343698213a48c7566c510623d66d59d8336a6830509324eb14ad708d12b59b231c266bcd0e5b09921ab523a88b444d88926dc28ec96461a2355426308f3c8ed468d5509ec1da8d2d4869b898b518476a4aa94545cb35e6af09cc04f1918ad0f34d95adf15ab50a596b45f2345da16b0d3b4535be76b5676444f90d54953a3e65b2318a66a2af39883cd538ad04535412835396b7c9192da9c942835b79bb5c226eb50f92965ad1272a0c8c16679274afaecec2b489346821e33d5753a1a33d5049ba835d57a5b538e844941141385015ed354a315f35329627d1d9d8a54947933450512c5a9ace1273)
(k 9 16 0x778893d15741535f21314492f1126e9e8ab98be5964c5111c284ca41cdc26aa532b1c24a54b3b419214ec504628ad789f286cf6aea7ca626504b1cec9e8b598d2c749a29e87ed04d1aa8eb3864b3f0949313a9c2433d8cd384789aa974186f8d5549e21aab921aad316ba5310d3e8f13f54a70a0d161aaa510d6aae4314b92992d41b34e74f9188aa4462b8408ba0cc62ab927e1ce7b1b2ae9f8910e6a11169da7ca40e725708314e6f966cdde61964f5414c69632c9b137319d894a5a5314a94a5a9ba99cc4c484ca69622c6acc4628ed4669a35662970fd968629d31d4b519a6a62a50b5316123b54a435c2c19da0c2433d4a6960d1315f2cd0c176b844b8c57cc766e19ab53148ca5c4d9d25088b62b0676f302d4e645c3486cb541a791d0a64dbac2d61a748a0d355d62cec6a98a6890d0e6d5315724050d106c56686ac04c511639ba54b4f9e8b114a5aa6c5a8836fd2c458590c54588d2d53a3c94ce619a52964b1418c116a4e9cc4356a8b4dd3e6323b795c33531599e619ab33cd2e5780cf374dbcc354de354ceb31aa5798ec606f6fa82b3759153f42e662d511d5a8b96ac347497294a1a2b5ab1345888c85310fd9b91d788b9284ad225ab3b1378e89d9483aa9a316233796d4c2052e23ad5508629ab1d448275731109b408eb4ed0b296f8b93349d92242c75dab32767c85a9a2bd3845993645cee3a1d25298a1ec8b6ad3e531312145439c7572484314d12e4ce2d4d139c74315c25354a5359b2d9b89d1a29115a68a5c8e9fa76a8652f31420a574bf50d2baa0b145752252972d54595335474bc50d5a88b1d22958b3d172508d544cc41aab93367a286630d6f8e91e33923a5cc44559e2fd68c8c875b)))))
(br 145
(br 111
(k 9 15 0x9fa3a9c9ec832728e9ac57854a34a125e5a0f72d4e53a1ac7b1e26aa0e7e430c657cd6eb29e3ccad1aa831726b083aaa9e7e8b14a2964a2ccbf7a91d0832256a2d4993ebd43e8875ab35a21a2ab3d4a1bac68943b089bda6aa2cea69eb355af91313456a156eb6a8b51725bd1f29e3a22ab946af4275c244c4eae51ac579c4415b2917278af54d6a8235aab931468be45c9a247d5af1968f909d5eba64a15acd2e49918a5c95abd0ad5c8ad4ad19668e95845cd56273f8a8d51464f93a810c588846ae5d2788789733f8c8d11d2ad0e9a2972c5b89d428ab92b5e203dae623551064e9464bba4aac667e3c63ebd8ec2c688629d268cde3a2b4c507da2b459a162bf102c513258b45ea316225155529d33152509622a4a16abd412b40b5542af0b39ba522cdaacd8c835a742b5e26a8a1515394e86b106a79f90c6898a2fd3a788a7315aa8b89bf4285ea7099a183150a79ec6d33182304b9889c22e57b4548875c44759ead50f52e5ab4d0b96a9d466a653e0a6bac978eb59515e2bd0631d67944e42d50f2319ea2459af919a45457c852d7a8a7c8450cb627291f289afe4cc5ecb6aae15685393d558ab1e6d34f1c22f49f1c2919b89f2749198dbc9b855d5479a7c842ac8d2d4eb888b51568d909e2214892b49d70923450569d4bd386aa2bc53a68afa9885a7cce3b0d)
(br 117
(k 9 14 0x33ca750c6ad7ca094196a73671aa496cb3f139474d623a9288d3c4ab9ecfd4e13d2ad4ed516a2ae4a08b9eaadaaad888a72fca18d53eab44c92e45b162af90cd24abd3a44dae4c51eaa13a8b93143e9d22fd8b150a17c9aa4e682f5488f51415cb353e35462942811625a99a508b55f98a750975a93a274a53d4e94953628d42cf17e494e94daf63a1113c57a7b14a4d9328b0e9495365a8b39d29b50d16430911e49d3d8b9354a19d2f14594c4cd2db388dc75259b9cd5b0b2ba1aa5399839afcf53348a9457494eb522aae94e9992d4cecf554f92116a92d14536deb3cce3a2168b089d7d3b458f2a7142789454b622b526f250afaaa8a8e89295f6729ccd5b0d22a9c89ea6ea1c544e95a629326327288d544757a3c59a475ea29b1d62cfeba15678a3696af44294acd02f6de858da5ac525a204b93c67ef52de2e4c5358a50c52b50a7953c56822145cb34538a925c86a3a855faf45c942a5097b08975fb142fd7a66857af62a25af15284eec28d6294c10a4baf4cdaa94a8aa6e6627486a848aa72ab3c478cbc13abf3395f3713a22d522049d5082f6ba612a42b4bd53a1556294cd78cfe4b01)
(br 141
(k 9 16 0xb9079a0286ae50a29c86ae5e232c80ae4a766852c04ad0f5296024895aa91c252a024895af11a22358a245015395acd11d3c4fdfa0c76f0c1628b9294a9232cdaacfe0286cec2e4f54348697ec54887cd7d6f17e335722ac8d62cfe0210d5a16a6b79a1c29c599bc28468bc63a809ee9e1eaa10fa42d325ab1499ae4d12f8509661f2f553a447cbcc29d9a504669eaa7b78e13d67f0143a8c529c25c89913e51922688cd4cbc4216cd3d5a28d2d4be14e45c0478bf6762e4b309959ab414b013d57256a344e8e1569eabf15ab54399c474ad5a90d1494c4d65153171b45331293e5fa8693b5360325af85ea34c51c2bf284475fae310d292aac74ca5e8bf314ad8aad4ac8789431d2b4f327870afccf250cd7c91d8588aaaa52af4b7b1446b3602335fb412228e932529565090b1d846a95c6d19b8a52651d3cc1f9d47c8d533602294cd7ed042d4ad86a02bd0d5508b362838d42fd06b628e350c054a18a6ac44628a52757a6ac045ec35722d4b916ac52cd9a371ea5687ea22751e2bd2ae3a15afd7993e9e731162b5321ada22e41ae025eb45564cc0e70ba7a66ad13345b2c264a79f4e6e34686b23acb1122228a9f53ed122a22c738587318e1aad5a8f50616ac044c9a2fd15f928f1a7c3542af)
(br 87
(k 8 14 0x2a5427d17ad125a356430124a494d13c57a344969f56a6a8ad1aa7d345fb1108b568631964d95cfa19a5e96a9b2e42acf1b3b44d71542c3ea3e224b9344ad0b52b9f51f88a1653c4556a44521456aa9f16a2434faaab61b4b12524a5a8d6f524a3d56b5507aa256a4546ac450192c7c2b9c6405aa38d2e1ab151ab115a9f53635423602cd1f5720fa7b08d8f91f42ce33ea6c1f480b54ae3554385a2d5a07d4d9253db554214d78c7426d6b1512d4756a668f138d5af92262d48ebc616f51c6558bd295e3011e23e96f508d626dc6fd68cfc2d5a21e71d5687ca33552861627a469f44495a6884d9c66aa34fa34543197e8bd29471c5456936d509b7e8b9668fd528569fa47e9b1d8a91f23e7e9f5aa8d11d7ea4a185aaa1808589f26aa7c35676a29c2ad1aa2f44bb56770120292c761b33)
(br 153
(k 9 14 0x5547d31419a52a3b374a42b49b8e99a52bc43eb5632fd115355722e4c52b46b6683a69e399d4cf8e8d51ab3122a929293563298b346a878ba4ea3a59f1d4dc2c2e63a70860a6c8e95ab96a862c7426d9a14b4d8ecdc2963a4762ab92622e4a726d9a9db551a334a519a2b54a4c4e94db55e30106aae47c9aacd4f89dac4d51e2cd3855a08d9888d9db54e180885334f12cf3b0bf4e95a7325e9288d2d4f10d53c91a5adbe9a9b8ec3462850c75fa172f118a6aa860227d010e71d868fd434669729f1727c9fb3929f1d0a73159a8e8b978c04a60cd4894d494e98ec2c354cd8c874bc4a18ebf45347d3563b0d0e95291f6a93117b1d4688eb5543014da8c6887d4755a62848b5432e628cb34659371d858c53445e9aa2b54a2b47d3559b1906797b4f4ec9ba6e331d7e8fd4c45662a10315628cb26daacd0bd3162ae10e1659aa62852d3463384bd1e26a9c73b4285554d52cdce3798cd2b4329d29d26e4eaf4659a227474a057aa52761f57ad54dc76021964f8bd8089da8a45bf4d556b345e95a0bd2b4f74d0f32f80b844d81be02e11f474a6d3a3a4355374d3cc761a97)
(k 9 19 0x969ea869317edbc86a224b51178888a5f638a8988aba0c6498d55fa9108a9fa86b1478b459a5ca7c68a22858cd3d5fb3922a88bcc7aa225545dcb553eab2d8690d2174134486b845aa8268886ab516f58a8d5294346328686ac650d45b34949aa8aa1af57ea5c888d538c7a96e024450116dfa334fd45438cf18abd488d3d323f47a95a62c544d8cd359c7011ea66c2c7099a38dea991e680860bcc3d5fb292ba16445016a8f53f4f3719f68213a789c6f50813c4e37ac5470c44419370b5a87ec4c40441bf52245488ad53615b0152c741e70126efd2b8f135b347887e90c6b33e2a23af189bd5a22b4f313a789726b23a3c4d59ca9c9e87d0832457ef51061f522d10faad0a53350656b162af91aa2ae3a1a2b523a5cab48ab15e71115a2948aa32cd3d506554469f4e94d8465e2cd23abf13a52b14d13588ec648c97ef523ae93459e33478a32f513a2acd5aa88d2ae73130e978a2b1d53bf45286b5c8a5315c20a9215566aa94f5156e12e44e9726aa32cd0ad7a8a18b2a72b59a5cbc69e3844e8a0a357278bd50e23aab2e44963a74bc420cae4654ed59d8cd2748a99ab90fd42919669643366e11a576a9f42e4f18e9aae94dc0456a9e454d58995518a569a3153c46ac646ac059a2866aa44585419694378ab496c04aa98b397a89b0d18989d2e4d53a4f1a7911554e94d9d43a69e4e5113a536cf8ec2d1623a205eb1f11f8ec4435632204949026ac65ea09d4d9a2cf13a6aa9e3afd11d1ea812ad9e19a9d2e44d89b5eb554e1371d0b9a09362e4d52fbd63f011194059a4654f172d116a8fa6e3a50440b44d52e46889b40973157ac2d473f))))))
(br 133
(br 120
(k 9 16 0x2b4b90a556a6425c41a955adf344449d25c86fa2683688d10eba6ba446cc56a2e41769998b457a37caf266116532ce862868b2f66eeb097aba5a4b67e23ce99985d92e45ca4bd97c4d5b152224293126e99bacea28a4cdd64ce268b37cac93989a655a3ad310915c9453ac9756b7d7a12e45977132bc5366698bad6b0d051ad44ea2c4eb7c4894d80a966227e12db8aab3f56a2c4489ccb5424555adf898e922496a8450a4414e8626c6114d4594e6645439c656a50d196fab5d6d52024a519568f94650108b9097ab907590a52ada293317a19683012e4a1a821d64bb54a1a94b1be6660eb554cab42b48352b465a4e45a932f92f61acd1152d4855882255e75ad502112669d66f2028ca05aa12f390913a5164188b37c4199ad13d86fc04aac644dba52f3f0ad6f96a2246aa84225aae91363985926ca6ad99bac9bc54a18809d268d0d199f84555ab511657b466e29422d7eeb26e9b1374da8c26e9e26e6e73045ae4a5a78ad75898a9e6f2fd365399d34ea0df4cdab1909d09b36a448b6a94ae902ca329799826ca599ba452d0d1645497295bead08b569371be9fa0d4ad19493f50c6694b4f0ea668851d29b52ccc4594641b442668b5f9122954268ad59e12e9b10d4dad42457225d5adf14652936d15ec745895a2871d27e4fe3ad50d58ca6227e7533e3b4f10f4109d5f94356ca51614b1b1031d21c1073f8eb3d6a23f390ad5065f152373129a23eada0cb4669069c9762eca956ca53225f152373109fa654d4694d52cb45299b2925246ca6cfd393a8a367c75a2f5)
(br 95
(k 8 12 0x166913d47aa1c3d55a8e8813550689a360cf8ea448729e29a8aab50eb90d548a0233e3a9b44e668b12d7a894a0e121ea8484cbd5097196e7e14d8ea6d1399a5c4a5222b50e10eb9048b566213b295363a9b9991d4250655499d3c356aa17355464bd8ecfe26df054c74ad4589f17a9d358b524a74a028696abd4d9154b496c344ec744849bc552d45ab42a49d8ea021628b56ccca62b53f89891132ad13a2457a9b25e9f0c52f4f2969154b53284a5d66eb)
(br 90
(k 9 14 0xda449d628c975ec7525092a3e4ce5651398832b50e20d7b450c534546314a123a8934466a3a75ab4e71b2127a856c54f54c97ae311b284e632c39ab43550ea12d82259a37d364fdd6750a16a8d556a1ccf378df1c629a8b37dab3f4192b1ab2f28a4761a28a98a3aaa9d4bd6accc20daa71cfd2f19087398ad458518a14fa04629a256a346895a8b21cb60fa733ac474faa315a8b13a718ad6a8eb3a9329b27e4cd3f56a1cde4cc205eac50a33e90e4ace6a1088d54e6ad17a3d5314e8a16aa1a9b13f3ab8d2e286df17628abb959093d6862ec9789d5c509a228466ab5aa71cfd072d1362668b2eca61d677075c358a5326d4626268a6c629a24da7c21a99344a6bb0f966911759417aab4e60e7454344d8ad66b55074b22a272a31159ccfc9cccd364e4535367328ce3222ad579251627cc3426d631910e8ab4446eaa1471b4fe733166826c874195b3f1a256abc3b4a55093998827d2b39d35a32d13e56c6dea1027326c8a912af0af26e7e4fd1226cad3462a46d114569a750a34cd36bd0a545841b4546344e6cf8e8a307386a8486a6c628b89d4bd4dc742994139ab5d737)
(k 9 16 0x2f6229b38c14a9b6689b5ec042033337d3671c346f880baec244c426ae739590971b145298a4c94d1232984931245da11ac5252a525299a0bd4759ea899133d6c244cde44d161133d53244d1d5ea3c898617aca49fb8e8250423e27612b275be489c348ec066619a90c343a94a4758b016fab4948809f2af9284da8c4e9cc3aa52af8e828aaf6ac04ed15f0d0d151bd47a8733a99f1d8d90d1eb290cf29460a6603251aa3aa5228d9f1d758df0bb37e1a0fb257ca3aad04d9c7094a44bb3e3aa51d68ea1a504991d68eca612c5131434de10ef9929310759c95b0d6fb54948de272d52ee4a3e5414a45dd3480cbe1225e972ed3214aaf1068ea8c46932bb68bd44b9316f8f5488753d53e172df9589892ed58e87a9cd76ed96a848a9aa425ea4ad2f52ec63554628caf7184ddab650eb17271cfe3a4c451cfc54c55da116ad11275a62a96adc4849be688af719474d3a8444d15caa4a31965ca44a09ea4cdab011d63d4eb39a26ad4385d9474d1d699c759e2ecdf11d39a26ad0e6849beaf26ca35e84fdd657c744a4eb2ee3aa513f518a528c9fc4d76f50f5b890e1767328e9aed0ed5c9ea4cdd61eb0106f9fc75462967d27e96bb55e1cca36fb554220452a3d29136d512d5e94a3b5aa4b59a4b5ea8487aa045eb8c76b567ea32962525f44e7ebb29e4c69613650b567edf418898b175c544cd9f1d1d25694d3e94d33e3aa50fa4594d84bd40913ac742b69aa539867cce1a2ccad15a8b1f4df94b349f873998999d51e4ce1aed21aa689b1cca320256a1c2863a56ca6664fc4fe3a7a99a7527e8776875a8439906ad6fb5496a664c5da6f8749668125e8f84af52f19))))
(br 137
(br 120
(k 8 14 0x4fc4bd4f1b37c7c97f33222949f34f384889f217adf97c345a8f5459296fa0c22c6ab7ceb17a97978eb94875c3622132869a2cd13a50b55f339035536df3ac3790d5fa2c7a9be2744b5c30d99a5e5e1171b1666ab7e524fd1b25a92bae2215e484aac95173f2422fe4aeb24a556529c9559789fa2d571b1d645886a2cde4bccdf2ad06f344f64a54e1f34f4cc388bf4e8bf7acfd162d48b0757ab44384a5334ad908cd38856b34a515ab54eccd2e035d5da2972ad5e20c5ea5c4fd064fd7ea747c5f8d12b49b4bccdbe55c9756c17a55c6eae2f67ea70bd4b97f3375c741224baf45692ee1978973ae224c4973ae3a454a514adf7e85aa2466b44a121a20e3aad23a116e192a2a669c4335125091d4547094b2556c85f212f3f11525d5b291414f6ae25e9e25c68aae863867e224a527e979dc75eabb)
(k 9 15 0x7e9eaa92cc5492f8a84750a474f95491d8aa9e7e214a92528ec56668b1094e9c64366697115434f51f22f62a869eb579490d8891b22aa74cc7acfe3a252f597bac949214a4fdad88e9ec7ecc41728b94c548ebad4e43666df12547456c867e3f4314ad52c848a95ef50e952cfd7609fc554e8b18a1daf93f48a29642bb8d8f52422164aad474849eabb758ab1571b22a998bb8d88d956ed1a315228eb4cc56c6d0e2b48d9c6c590be433656799215dc244b91675890aeceb558234831f67ebb71bd56a1faa92cc548b98a92156a3a0adafc563699a2c970ad7c8ad475eaeb2529092956a3a3b4f53161228499a45fadf5fd041eaa92cd7e13a6a97e55cfc5fccd160f352982a12b69f9158daad5e4e49cc44504b58ebd495a2b097587995a8721a9b20c9595a5052979906a113a2b6b699afdbe264ad29452a0c475293d8c523a76bd51e4752941a84385414748a22c8d90870c35093ace23ac7594b577aaad761a2431a256a2c7e837a64b586879d04346531d7aaec569a25a8d10657494268bb5fa256689accf38c71aee122834538deb3f1e688a3a408c1ab640bd6524e4ad868ad15b450d17a98a56ca456c3516df2128e8b5888f597baca0a5e8e9414bd298492f0755697b2986ccd2f2d23a4b652424f55c92f53c8b6a911272968bb84cbdd60fd3d6d7490a73385ec5577532923b48a976fda0a8b5f1162347aaac76a85774f8d87692ebb5052f2366a8e33565e38cd58ebf6664bc749415563697bb44e62259820d4e50b55befd12f708eb22cbba08d546dda38cd58ebd67f19))
(br 141
(br 95
(k 8 11 0xe14a484a1a70878a2d220bd80957869add71d07b21ede4259eb30f91c259cbec64042cd0b099d8f943b8c315c21c29f1d755869fa4a448be5ea25e958f9aaa4438d6f7c84e98ae3888c570a7e122f4c519e851a3110c5709eaf90eb386661aa70ccd166fa132f8086fd4d632c7370fd548f519e3f50d99a45e24cdbf4f16615a9121a84a759e1ecfd1e30d42667571224e955349015586f96b375050a84dbe3a73)
(br 120
(k 8 13 0x1668eab5110a152889284bb9887ca247cb44949f259ab59a38d297a89fa8255c943488934557310f53791638ccf68cde3afd04fa648bb886f94e51af4cd3d4e1978e112229f39428ad5ab35f229cdf1d6b5888b525e5b133ab871d669e6f2de2d59e99cdc50e9eab8ec344c91519a7ed045391e689434d5284e9cca314ecd294eb5e84494ecd14ea56a844b446796467a14345c653868a9e91234a7a159e5b0bd999be4588929452b3da33715238d3a519664ec751d6bd978cf14671966bd349bc6794615ab39faae3b01)
(br 90
(k 7 13 0xf52826089f2ad371f5c2c50cd4751628c334f5a6a7cfad10cda08cd475a28919a68ab42b5d618ae179c445d8bb177314491d2ed421824291a449322ed573d4758a142ed1772f19e5354a4494d504fa50542f38c92b0c6284e6bb18a505424ed3d53a56f3a5c24758759ccc529d3e3e475c455a1f2f50997cb35760e6b5cce3b0d)
(k 9 14 0x32c3f55233d4a294eb3d55a7306ab34f553a8c529eae321a2b4a92945133c52cec98a1341398d151bb41db0d5c9d6518a7345c7111418a9da295fa7abcc3864a3d4fa1c2c53d5322ecf5378529c2c5176f56f870cbc929aa7a8bb6fbe61a1ea5b0f9579eaa91eb4b15e1cc6b1dd4a4a5eabb7e81cca34c9bec53d41eb4d519bed514633c37a8d0a548e71d080be51d9292f4c8eb47666769bf0d2827c9da7a8ed5783eb8d3334471cecf38ebf66e1c2f51727ab54177211b4a6a15db090ad708f56a9551773b76c344edda5d885176a53b612355ea16d3757bf632a12ca6a8cf8e8eb7c833d1e3e55a8b96856c5476848ae57a2ed1d62c24578f248916294f93ad0b01a0862942bb33c888ad282c51417ca3aa15dcac4c59ecb084a34d5888d14ddf2234769bf378e88ebf45091d62c246a8d15e89962909264d152c06826b19e1428d22462942772024b5f21de131f9588d10d46bb484880d0532c510914b01a0a84449093d51ad13588923a809ac7c89184a031f122cf65d4ce64e50133c424e13d5421dd8abb1012ecef43518a70d6df2227a8a0a146fa82898e93711f42d060219e855688cc2454dbf1f1093e5dacf489cd66214bd4a51114f96a6ee11fa316226914a7e8d17aa121dab9426228d0ad3465af906bb78d11be68cdc628a580d3e5b1d1a2428b90d142572c145442542857695a15e455728d2441ce628915e8f2cd7a0e70921280ae48489921602e162d05e6ab))))
(br 143
(k 9 13 0xd1559e31d0e32067e55bd48ec44768f14a4f96692d7a9338ec343d65a28268c75e2474a11e7411f2a08d18ecb5199f8f91a2285371d99c041cd561851533543968b546443aae7e99855a5288d5697090c13d4529c33f8a9114356a3053f8c8e129480b34f519a809eb3f78878ab466855be5ea0e65bd57414cdc23c4ab4cc7889155b463b011ea70c365a13fa1aac419c61068138d6a0a58ecfd573b052ad4a09d2a12a6abb79ce12bb2663cdda5361226f1d3d4d524a9989da3b3376c347a873475db095090d11d80cb43d4d17ca22404f5a0852b463b150c13a9ea1cc95d2c50aed4a55c8ca833f2565dd2e2b095588eb449b9e6891c639ab479c444ed3e3e55a8ec34444e634515334284d139d2d3e8ec256a13fa1c051145470892d4e3af978abc344ad9b83465af547556385e21375aa32f33c62215357c44cd12d94850cb5f2f51428c8ad2ee5a3e5e2e1119999e31d868d51ea70cb46089d2bdaa1ab3fa087cd344694b414765aab23a235ea474e1669336ac64529aa50c4dd373327ea1aad3b8ebc6020e6bb4ac948d18e84ace6a512b5c88545512bda0aaca5c6612df)
(k 9 14 0x9f8af37ceb12e1e69750cce6e2ec71a5c38e7f411c638d5e5db445d97e18cbd28af34bccc1e69799976df96896af4cd12d4fd4a37dc2f535437ce39f8cd2f4a5356671d29629f1d9992d305761a26aa6c6abd439906cd6f84b9f49f93f4bb4479b7d5efd8c84fcb1d36332f1be2a69712ed12a6df96c742be3a2666fc757e1c72f0df7a8df4fe63298cbf43acf2608399f55e384eb5f96338d3326620c3e9cec6df3ac38912688890c67d5aabe6e1c6f52b42b5bf011537a8ab8eb465af98a94b1ab1d15670aec3850626ce12e4e618ae1156b979b7c26e71c7471bf5153552e2748aaf4d55596aaf1aa8c97e3556aeb889250e72f1da9ec44252df41875ca66625333398c571afc1ccb9428e3628316c6bb37c4294a62cfd5620427e894b976ab27a8eb8d6b411be9f839abcb1b7c25ce6eb3587a9028328af33ad9e14550a048f08d2958a50aad76494d1285412a71d999150f9508a152aec8ea229771cb475a7e2669fbb68237d331c73f8e8285767397c66132b)))))))
(br 83
(br 141
(br 171
(k 9 16 0x2e48e95a79909455728b3ac7c8a57e8fd3e52189aec59a2a1152add6ad2ec4555acd7c8429e71509f1666742b3612088ae4cd5dc3459a5607d3f8a51f51685455e709a5ad445516434a9455d62128699f3b0f6af3ac7ed0443572579d6245f343298bb474455164545686f4cbe5763ac2b5f27aaa48ec544a5113e532bb3dd5626172854548aabd262627c8812349f8aa2c408f51451a1fcf54caec5da125c8bb7a9edc6bf1f27a8f922d563f452967093d479a2c79966afa58fd244799662cdfa3e48b89bd43d9663d5f2af548f940457c345794afd21a3e51d808b37ebd576425012128684698df35f52c3e62614cb344d766f66b244f6524a4ab8e89eb3433946f5093668c65e85192ceb378bd24d7f1d808bd2ec52c745dbd4cd044aae3b132bdfa2f4c91734d19a578b33349175cd4a699e2f5d65f9571d868eb38e220d17e95556a1a176ab52c745f91d495922b4a55dc4c8e8935fabc5a8ad688ad5fbac17675c34339771337b35f2f12262cdea0f54369a89192b35791d4a489a92fd0d142c254a474a921af1759294747691d3089abd4ed4750b09099a62f53563b012624d51218d66324bb52bf433e5e3d4af9ac35424a4a525210aa58ec4c5d9292656623afd4067e4269aaf23a549e2eb9290d4047ea0331135b4880c74fda09093f50d406966127e498a627c9e9eb1d40566850569671d10af580aa4808b93d662434fd262f5448fd5287ea025318d66bb9d9314d4949499ada47ed04599355a8f5222809f58a851aa768b50fac58e91d0c97997d53533017aaa48e899898fd21aed0e24c90d42bd52221af511a40a555e0fe4c4cefd52aec29f1d1aa49531528fb13252af7e89d2548586bc5f2d3)
(br 187
(br 105
(k 8 12 0x631ac5655589cbca787ab24d7231725795589886ce53d75c447595e2bdfa324bb7aa133514d516be2629ac250d406a64c696192fd9f9091eb012629cc34295e667c769f7d23a9a93512b42976ed4761225f1912b84d04a7c7535177317e9390edafcd467cbe1a50453e46d506d33e9f1d80a849c953989411eb39958529eb15978282c5aac4c55626f514d7aa3b0128276cc67e4744c4995d90b090bb98bf410e859cc341529c90ac523abb7ac069ef9)
(br 100
(k 8 15 0xcd10d2b4cd1b94b1193d5254c5e74f2790944ca1bfc7e9ea56a1ccf15a7fa127eaae7f651099a92318a56aae3a4e5354c5ea50d4b10f2386dbc8483e99b4d33cb63ce463fd233ce9615a529843f4f57fbc5573d0f622c7b17a535ea1fe9966d7c8e2f44d5ea38d9a993789129556bb080a963a2c29eb1452aec599e74b8484cb8ca6bcc918d59a9f2877a87c95663296f37f9fc8e94b3e4b2a7b234059a17a5b13a5e94aab848cd2f50d89b7c33612809017c89abf5013fc43be4b624a7b294f310d9a94588a4c434f59a9353e64ab3af909445014348698c52bcc88ace9615a7aa32334f192a7afd0bd9ec349fa7a10ecda0c0646af)
(k 9 17 0x45bcc71c0418d170d0ad4761a8088ec05157cb14808b92bdc6bd1fa14f5ea8ca0abe02cd0f315a08f394bd23798d598a1a8b38d72212a30f691abce35e89f19e5ca4457891a8d7b0166c641e610b4d80b55721aaff15e52842a7d6227dab352127ebb501668c510e4fa3acd18a2659b0d0b93ad1d3d58a3559b0191a84042c9602eb5e87ea02a53d486a02eb6293153ca1143015c8bd244355728b8c86aae42027f92af456a023aca53f4a110af93f88ec24fd45b141daa110a7e95af9488ed5c8f922c7e9f26313f90c4d4abba0aac29a79c4450d162b59b157f8f31d251aec5db342858a22445942a52cd7627cbb66a161227c57bcc52aec438ff348faad18a688855d89321d5acd7c86fa7c3fdaa76a22ad11657956f38c859c344f876a94bd1668528d7709088ab4c62b546ff22a494a0cf6124ad3d88bce9613d79c44428ab18dbe2ac874f86356c3646b508ea942b5fe15b1d7cad5a210d7cbacff13a5288b0dea35ac759e48d132be4067e9310eb323a6a9723548523d62534d5294f956a2c58a3a568912b5fe80a8c5363a29486be55a14b4d48ca6c7602af6691d21aad1157fa3b0120229e259fcaf8eb8c8e891abc8ea4697a8e02cd5e9113fc18d1a1ed4a1ed7a1fc631fe7b4c91c468f51f2cd4c8ff132cd5e9bc244a58e8f9474c60e24788d5694b1d14af989aad76f1)))
(br 203
(br 167
(k 9 13 0x2c4669015e8ed67a348e8cf56ad42659a678ad4057af12261faa933484b7d2671966c916a788892ccf9212809f23d5ff3f5d94b1c659b247fa26f13f9bc428a53e5764fcf978894a94f9101355bf3179864b7d26244648c96a9fd66ab0df3c63a253315347f9eca61eac915a851ea849f2df498435e2f98995510d448f74d0995dcc478837a6576f971afc2ce528e846b145351af510a13237acd76ed17642c76123d4d50de67c76022ed3f192890509acf164976a51922046f8eacc3090a475e2cf7e8bb0c998a9a67cbc2156667c761a504a91e64c95637aec21c997e9aaf10ee3f8809f4913790143a15f2d317237c789beb93347a97266878bd445ae4cd3cab422c7f3c5ea10e67a2d9ac910a6f91d628df648ed2c4d55c8872659a9186810a6b21da67883f984f164a94244ad5f91d1e7296287f22ca9116f164bd44895a64b35fa3d48e9aab90f13154a7a91d10ad55c86498a5366a2c5c846af59aa31ea3154a314a527671af43090ad55c9fe0323)
(br 159
(k 8 16 0xc52ec8995571afc7fa023a55af11223d57656a02d312524b019da623f6267f9ea24abd3f4cd84b2449a2659859c06322ed1d0df499c7015f8632c23e4cd3f4f5496be4c53da9c4cafb8c66a3a7eacd9214b64bf48ec04404c914abb92901b094198be5a65d226598ad404bb28480976ab8c89aa228eae4bb78880a4c98b8d7e176f9405a61ea6690e34cb357c043d5a659bf4988f17e8b3285eb13086ff64a2419319045c6676cd08764bd51d7e85864a2a47aa3a85336ab3b0bd3e64a5242f50b558ebae032323a5244750aa10853e99a292ad43b155508788cc5f2324ab15a648a13a4519f5766f7f85eba4a0a3a234a52f4ab5da1612b5)
(k 9 18 0x244f12d4c92ac4ed53898af49afc9491352e6a58d691934598866c24fd40469c943f55319212bacc4eb17e24afd3359269be676284ab19ec9282a5b4e562eca5454b3076ae495a02cd468df55c642ee26499c6bf1419593b14b41276a0a8af99287cc047c91abb98b4c98941525fa294cf282f992898bd69a16719525251aa668f96fcc68ac92e94d2774920299d147f9195e8f5649da3b51588891404f319ac96a8d32fcc97ccc41ec5e97e6919a23ca15da3456b5632244bb78866be511292fd64cd4424ffa68bf1257eb24cd7c9258a840572d5176fd3b45daf48097664b366217a769fa3259b3159d05120672ecc99a94d505e709232958bb32662ff26295a77110ada08cda49334ee4a988852ac6f95be56a28a91324a6ccd110b17897e2fd1956859abd93351d67c8eb3e55a3e60213caf335933b86886a33355249a8569933543bd49aa92eb0fd8c8df8685e9da889630d5687eb35934503361aad116c92788095266d554933cec37e1a555fa3f4df7990d64a033191d7c19cde126cd1ea988f57c9bd920bb849f26f52d6a33cf95f876a3b093f4f9435a62d7491657e8bf19ab53266a3f50da48c9a2d7c43478be6d353898cd2f444bc4b5324789926f2fdff2f)))
(br 127
(k 8 14 0x155115aa9298cd15353f4556262988ad54c649cf41ede64acc619d2624ca74d1465d8a5558749a3415a85dc4c935f879aa4314f59f94abb6485a99c7f0952362a3e94abb28de37d1155c976226bb5588e9eab908eba54abb788bb0ad8ebc452bd48ea267995b152267d3a56a4543c5d22ec67bc515aa94c932bf135f8ad27ea6b548cbf4a69139fbd5928b044c04519d616e9b196a9351473f03daec7f799474d7a87b224a57e92b14b4f13f29577551265195531bc63aa10c52b56a2aa8b122bb24d7e1fa8ec4c5d94c5da7263648635242ee2a8eab4569fa8eb45e2f91aa5d8cf588a699cbb5e8d52c452aed4229a2b62a344ad7cd04569466ac656a11624d5f58cce26af95d91c18c47a4cce4fcf95d88ea02cf3ac56be5466f7883d9163e4b7131f25319e2b5f29f98d92cd)
(br 117
(k 6 10 0x3e54311d1e28899ead7c91d84892b14bd4446299af918a2a4cd5ec76033f15a948a1848599a6314bf3352222c7b56cd61a2cc525ea86a445f91569cac3d946ad7c9492874d444315a659be6035f)
(br 137
(k 8 11 0x21c3f66b5f4bc4a69e0cd64cd6be2ecc997acc2d4f134c78d4e5e056d15eb294d411afd5d887569e741afc545f9093f4cd648b0a92435432f53da6cf222a08ed488df2cd764944666acd649655051125e9aa229126a88ab433da62f5e31d12578911475525559ac97e89ca648c9a64e4cd64cd51d7acfc5690e4891d3f4ad548915d8c52ec2b59a43ad4355225d87d21d5abfa092f15266d7c2b4cd678a9135569eacdaf99c336bebb6482b4fa454d543522bf23a21e4a4be1ac93345694a66aede22aa994a45d925314d1a0a935f14221d8a2447d21cf5aacfc9487f97d3da6f9)
(k 9 15 0x528e38a99e2fcc97cc247cbd42d62a678f1325f291b34176a5176f917e2156b15848dc7a99a918f522ce316acd8a880d351548d4a19b557c866cf50d678a5067a34a52f60286ae4509f3091bcbc678fd2b4857c8853c4df2ec7897618a6b69bf54a0a3679674b0b33e5a68537c3d966bb166678853b50d7ca44a6842aed6a1ecdf1fd921fd56102bb214a69fda6a5848bb3253f17664acc4058a2447b22d932318a649a65da943d8ee37be49f83fb24c534d4a21ac9202c591862c8c5db243b8bb3fb4df24b7a8768699771d25e94a82ed509c70908531421646215e2a58e879840d350b1d7a837cfc284ab45a95ab0119e2cccf888a334cb333e5e4ce470d5c93f2022d4c984d347e894c6437bc546cf10133d9278be4325168686aa7ccf1ac6f80c8d9b4f09192256c4427e46a186911222d5808c93c464c8c64bf42b56a78891c3592f907ca14ad0c5469f2a391c059a27cad3cc14259b56524fe6ac91664d4ad326470d0c991c0443501629355f90d2729fc05a62730d64be5ea34c7ca4501282f31253c8f33f8b3278929e4529f27f3099a4fc9aa7a92a94f96fb261287)))))))
(br 137
(br 105
(k 8 13 0x21a7eac54f0c999939a794c4ec3e5aa33dfb331aa7a95a33dfb39b38f10ada2c44e93f44ceaa95933484fd64b56be67242356822b25f8cefd276d57c93921a6ac8476a1a7e9ab311325d993251e218afd6acae22424f9444e92b45992b4e5d64e61a7cb56522ac86ab4e92669094f788b39ca1ad527218a7aa62d59d95935556fd8ed5c748a55687d435fa3f5396a8e916251592fd2b59e1936b273671023554b5794cbc9c87d2943f539a0bd455d3f9e9ea4a4d595a0c84a1a7e8fd435aa88a44528a4bd68288ab58a1397aa1a8eb542361a355eaad5c8ed3e4692e47ea041f5fa3f5ea8d1fa494fd7aa65763542a64a33e721533f3e5aaf51396ac344be1a4bdea23af50871f67af96abc488a4b092762bef99991dab8974e48ebc67e2447d354a5264cf97bf5928f)
(br 117
(k 7 10 0x3e47caaf251ea868bd94a3adf21b110ab929be6a91113f55ab4d57c85eb7e1341125252df355eb190bb6f9aa9c84e57b0d8e939889214748ece42ecbf56c9492a1b11355f2f1092c542b6bf454fc9fce4f618ad51aa4e862a1e7ead12156c368628b5f0ad439333f242a2c35bf23)
(br 111
(k 9 16 0x1aa94bd46a92f7a84bd5ac986a2c948ad21ac991abc5a92362888a3af18686ac6459bc5237a866a1b2f19a92a1b677dce4504d5af8f5056d05eab91eaf1434f2324a54c48e90d5693d515921626aab4314ad3561ac93cebf23458bb56ca18c99e8ad3269f2357c845297e4752e129afb248ebc61a21a9114aad1e286b25f7332822766225ca564888a3b45166d58c8a2cbd337d8992f51117b1d78853c79d7f0e16edf4591bf43e8c52ed4a5c878a964a1aa5cbec2ee82f1b3919282fb66816e467d91d78d0c948bd2ede2214492b4cd5cd04f22bebb0fb9a8f13ee53672462f4a52b65279c948c856d7e467db355e1e6fb2aa79c8c46a322ede25fcbd17151195e8c5354cd4891527ac53367217a6ac645aa7216c6aa2e47155686ac4422e7a16a7d274ad92bc5922f48c98ac917a2b4bd7d911475928f18a5e9f610e45c457e445929d0838c8914e5f65092b4757e28421c9188b141635536c6592d51114757e2b525649234748723aa55ebc5fa48476a3a21d721aac52857f4128215ab910a50b5561908e1204b9142d59cc8c2ed1e23a19e8297a721eec28d2fd7220cb92fdab191c29181f57ee18ebc5eb3f2522f5724c44e8ed5ccfd15aa85ed144699a25e9aa34bf7697ab98c8c52441958af37d89aa4abd3f4cd25e17b1192a6a9d26a2758a6d27a1b53a5e8bd6692f86cc466a1a4a49121ae162a5c13b3d629fa4a49d92a959309)
(br 93
(k 8 12 0x3b52f1c28aa42ad0f94fe43112ae2853144532fd17e0ab8a8c5156ad90be4929e6f5156fdab9213d67f411f2254bd8484365f094c8c507d6287d5ec26227988e8f992d5c3fe827cccdfac92127e8e93d46491a5297afd998909eaad1da7fba5119fc6494a422522d63b439c85299af93f452866be68a264e911aad8a9e42829ca65f294abeae1254c95af92c28b9984ccbce94446686694b2156be48ebd67ef1)
(br 153
(k 8 13 0x23cd51aab906abe55a8ead45cbc4435aa334c59c91516270b34529f270a5ec556bec3f478b55151c225e94ac62b55568e122a4bde2d53f63abf0fa528a56687a91d78cfc3c5f6a52be7dbe55a3d494a3af11f618c87afbe5aa19a78cfca52bef97eb246a86ad7e3210ef91fa295aa494494f6d57cd7d922b4d53f42874156a3b155f846a827c8bd334f6ad24a7eb25f6af2723d50d6483266af91f31543470a8278c74324bd2b99e7fce48ea2a325f23fcc51928f7a8fb09d70b261a3d43d63a1e61ac9275e32f568c50f15898a2c57e6318a3fd7e9917ecf15abd08f2fcbd33e3213abd78c7423c6326447b3dea505193c54a4747fd058ac97e862a449093aad475d297)
(k 9 16 0xf31254e52b7c8bd94a3af12be3f50d3d52ec90fdb4925354fd7c9290ad355f32b4762abf11e474f53d8f54741ed5b15979d207f99e729913abd7e8bd3147b1fe18c7a92f8eb84bd78ab4e90c52fcc9318c9678c913a7b5ebf4862222f5d2568c97e8fd7a9a4709113f52f4c99e25656a658a5e92f2128ec4478bf5927d1e2a18f138cce3151e912d93b2648882d9f5aa2ccac5fa763c4fd5ec743f48eb557e910bf4987d31897173233ecbf1f29299af13d83dafcbd2dab42b6222222b6468ebc64a0f6f91ea1f44c9ec8792bc5aa48d1d2863392548cf69e90c9a8f18e8d522278ab4f51e325b29353e5259e96dfac95783d5aab12fc4694a6a956c50c5335fa334f16aa441fab13859a2e4ab6293b21cab6ace411a5894a3b4f6fd91862c44e91454d5f678d0e422acc533470a4af108d294b191c546a91a529235887c9aacd288d5438b95592570c86aa1aab91c21f67158b34559aac59cab47a9fe314bf2adfa2ace178c7466a22156fb3fc8e8328b27b1c43ecf64af15686295a3e99af91234be7a7aa4a8ebc5aa1aacd3c4338d5978b119aa547cec3da1c2951eab7eb25173f))))))
(br 145
(br 134
(k 9 15 0x3843f5ea708fd669ec648c97a9c2384bd2659b2f0589aacd488d538478ae458b355a2e45eb3602a31fa6a8429e23f59b4f3d84f978649c2354fd668ad3245ea75367b4b8b93146a887a28b12349d1e69e2e4cd386c6ad06297a79a78b513abd4dc74355721e24959a9d5ec0547331e217b01266c92028a9e2ad9294507b64c862228c4069e8e9ec1ed5a64c85156a8bd202cd044b34669ee66c97eabc8893b2bd21455aa32464abdfa0c96a95af52e41e290c74c9a699e9b978b9162ad0d55cc0499a431d51b4c56a226a80f3335eba44cecf253d85a9556ad7525080c94f2ada190124b154841e55b4551bac336be558334b9aaa532118a66bf47e8385927b13e649ae669d0c9788e12e6420f635da4569226493f75999e69e2449f1ea6692170ab47ea4222dc2c9439450f94389710cd631ccc2f4c966bf47a891669c315b1822daab92443cab44f62aa2a0c3cc7dd62e4335323350e5eab4469335ec74998d5908438f640bf43e95a63a2b255edf)
(br 136
(k 7 12 0x1e6e116a708813c572a3192628671e26aa2ca34d8a35c82357b0170cfc35592628bd315c245422e2af35cb7c202f94ec9b8e879c5572d31aa3b4d590856c94d57887995b45172688bd356031d8a895192d522a6ac74b08c99e85ebecb38c8bd2b5a3457eabc2b41beab8eb456a2f42e4ab5ec5602eb)
(k 9 16 0x384cd3543355a6aa2c7097a668f33348b6accc709723559aa30cd5194579abc2b5c25e9aa66b7c66929355925f8f51e23d51d718836ab34bf156334a96ab267e23a799e45ea76671e6334bd3ccf34b0cd3d4f6474f52ab3b33cfd2e162cf3548eaf4788bd6ab35463c4d51aaf505092eb111a41af5aacd6f8429ab1d0d564bd42056235592a569846b2459af453d3f7aa8b290b12959a167455ebc4339e6e317a8e9e622c8d19281b1b555efd1be4fd1657858d4d5897adf27e244a337ec6d566840af42057ad101c640af5a2afa1c743e96626455ac57e62bd4489622bdc60b12f6c7196ab35fa03ea05eaf33548e95ad112f7a9fa1c6af3ad5a6a8e13acaf6fafc11621da6f37a8f328dc22b4d575b146ab35f315141928e93c4559e3259f8688ad9fbd42acd36299a3c57aeb9c8f534c78972eb1ea929aaaf9985195ebd3348f8b9519e6f514a38d9a294c97abf44b8a334d724fc27efd64a5ca31fad37a87b19c5ca2ca36684e69af51fb3b06728d1a3db355ed58c92f0a1aad215689d2ac51952b974864942cd2adaa17a852ac6697ae317a2f59a2f6bad57e855b24bd17ae91925eab45597ad578cfc719e22f5fa2f5d22e4c92f5aa15efd11657b54a625c9b1d2eb2bcf62e4bd5184ba6d63384669677892ebd978d52f4ae88b34d0a54ae5e7338e85c9e4971ea70a2c5651625c8b4d8d53cc4bc46bcd728b28ec73309b3d4e103eaf5aacd4b8d531457cab6aae516354b951cfc3cd721e6c508d79ae5ead30f3b389911aad9f8a1af5e23cc46ab57215a4094a5ec75aaaf17a2e5461e4b90675ebc55a0ad55b14b974bae2b01)))
(br 143
(k 9 16 0x3acff1be3fdd7190445675b2027fd0dd6f113b6fbec3d4ff2e433cf97fccd1517af15188a8f953666ff5d8769ea86c842a74150d3343c55be444a1c548684cd5a6fd062ab521a74a23191fe4760226735868bd88bc5d679099bec7aa3a4cdfef1518c90cd9c8c588bec4cd923e50ef16f84050da1911a591d99bc5d69d1e219a8ab7c5c9153e59aa37d91d1e220d6aeb16651bee221e29daec4da7610c41b1466b250edf1ea8e8b9335f6a316633632475e2eb80cfc798f35d8a29ff155e99a37cf320266b55423fc7c9fe670f928d0ead3cd6a17a8ea1a7fd0c11d8693580af5d62d4bd8a9f2a311d86a0288acde227e599e613a7fa8b4d3e47cb5667012971129657e6629b33448afccdf252d670d6485ec051137c1254557a7b99bcc8a87cc059aa37dabc1664cb242d49d64c44e9578e910674ad519758b30f92cc97a6593250c56496b1116a8cba576474758ff469413fd7abb25f1919a80bed462f48ea5e9dc64156a53e68624abd262c523aa541b242cca362864be59afb6fc24426a63cd42434569aac921a84ad44750d74946234a556901156a6c55aa40419ecf1579ae5364050d4a416a812028d8ac44929aaf514a8ac742d623091ea529258abcd5e4342ee5e24af5434ed47c267618a3a44ee72c5468c58ec044cdaa5893b8ea530d1e221ab9569aa214a5c544ed0a4ee730d5ac45d6d3)
(br 149
(k 9 17 0x354fd0559c6fd1a6d537e7f4115a6a9be978759a667d5d3e2e2a08fd37cd5ae84690252abe9b3f0df2ecafa699f57448bb34cbd1766997aa1ab469b54dfa7bc4354f3999337e83367efda0943266fd19a5e8632f666579d6d578bfc4fe3a7a99a4fd5e75852aecdf34c3c69a25daa19ad552abcebbc8799bef51becd07b57b554213f6ab3466b7c4ce4a79abc76b4df6066af5ab3f2ec7994b4fdaaaf1aaeb7f8a7ccc999c73f1ea66b7c1fe89296c6bb2c69987fa34fb9fabc2853b4b8c9448972ed4ad37ec642e457b551d495e2554b51c3253b4d514b4fdfec59093f13169a6c69a3aaf097a58c99fbfdfa1e3252f47fad45eb546ab4dd711078c754a38d721f2bb37dc20d12b5e27a99a970cd31906df1ea5cb4c960d566a5c4bd5f5f99adf25e929f2d34d9110ad57c569e5e2f911ed3758555c68888f7cddc3e57e3e4e378d5c7199a3c4d37cd7d5f1517669862ca4e33ec57976c90c555b4c6697a7d8529f2af648a514a75b15a68f928bd2d47f92648b149aa4a5aa2aaf18a1fec55f8c56496abb17a2e56aeb0b95a88aae58ad3888264bd4a4ff419267187fa0e964752926cff99a5c1eaaba4d3338d2e1fec93ed9aaf1fe998ff0cef915633a96c6bb2764ee8a55d561f2c50a164a9652d37e87f85ebfe969713a16a7aa5c7aa4b4b64abc6288a90ab53144bcba4bb268a324a7b16523d5155cb4de63242bcb95f9f64a592632627ca7eab849593534a6be831923245eaacafa5bcdbf09)
(k 9 16 0x43479819d4abb7e8d575c64464a679c84324b3bcc809e6853364a0f667cd47095ef9484354df6495b2986880d7c37d1a21d5a5ed9caf424434d556b349c95b29086ab4d566be42f61222c94a83675cbce2a0e15688f28d9a3c64a2f5d2454669c33f6f89d9a6519beb9192cd6acd421c52cece15683857adf354fd64ca414afd648a5283455e8df2825ec557229419cd322e8a9dae5aaf38c8bb0f6ad3ec2b562c90e90975f89764b561b211e60a1a3682fd15e50456a035f45b557e0c65791651ab4339465054d45b5451916f37d822d5a80b545dbf5e3151fa6a8fd3a44bb557e2b4d53cc15a97a6b245a8d518d12bfa0897262fd112e90d53a67a1aa749eca3a7e1de31d7fccc12f330d57ac843552e69bf6322e4949aa972d4988b54d8c57a972d38a8b91254e9734b0bb37e4ac91762957a2ecdf5cc6414ac522a81a28b131652204c53d4465297a93d5362a4663aa55cb4e1228c25e7733136df0ad5cb4c6993f34c59b7d724fc59b7dc3111361e651a6dc21ab3f0cd3f50d14ad599a2cdf0fd52b4e771909b699be4cc62b4c62b7de6434a312e51cfd3317286b7e03097d9211c24cc543ccbf8ad04f10b5a692e5281f4de4baf4e112ef38ac644543f6328abcd2e33480a24406129716a8cc55474b1923ecc94b8534c94bc36421925aa5c338514a4bd4bbc63a102949c238d321f4914b8813552938516bf080a5cf216a5e9767cd54ce2ab874a4e145bc62b331922d45dbc4c988822d5a80976f18a85d99b332f4a1a525ebc63a38c334528fabd49a5cbb19a409aa9488a962cd7084bc557aa38ccfdff2f))))))
(br 155
(br 75
(br 135
(k 9 16 0x25b0b26260be470c446ac7462a3a2bc8b7e8af3adaa216eb74d74418ad498759bd664c5c7411d6a98cd71b443a4e6498cd59bb40c6499c7551c67d3ed5a3f426d5b1d3ac419c67d8c87ec75a23f4d53066227d8b6b075ace162ba3c384cd2cc861cc3a99a7085ebac5eb857e832ba6619266ab47581e49d759bc6725a5f66acc708cd04eeb59b1415a5acb5c2bf49b7c24d3d4b449bf54a2ac6493338d1a88ad47ca2a38dfaa59891120cb325a52a4c2bcfa0ea735ac2c1a55a5356a4a48c9a27557956e315e2154a5ad393a8afa6cce3a3e51d0937c8b58ed5c4755a4a51d86a747ca724c69b2d04a672a695ce6598754a49971abd9a0df3ecae85a0c1f72d398df446c69327247515a6ccc2aaad8ea2a62b8dc2cb2428c86097a52bf460b566216b2d182ed708b31db210ad345f32d6683b476cf566cd052b449d22d5a4456acb0fa2cd6a6f89b56da299af63af3)
(br 133
(k 8 14 0xbd039ad63aaf1fe7aa3a2ab115a9db2d16a6085a9d48e8ff3d532768cb5a9cc8b57c544bd6615a831f6b34780ad26ceabd1c2c588bec55622b5518b30ad419668f1313856a7d87dce582a38ad2c2ce2a7a99280a3a07dab526af136379313846ab350eb3338b34783fd1988ad4fb11d23b5d5a8bd334c1a09f71551cfca185e9171518a5eba68223a8cacce90f1384cead5a88698b2d16674a724bd5b154c84e51d5acb546eb1aa60926127433a44d97ed51fe1aa955793639b04ce3051e2bc1553abb55e059469293e95ccf4d90c9c95a9310d3d65215af58a87ac552ba68c922aadb0843abc70b06722b45a95b4d274af8e9cd9629aa2c351d11556a0226e3b3f23a2b51d6a870ab44dc75972d0ad26e2a43470c567280b054733)
(br 138
(k 9 15 0x23cdf1a26fcd49f888b455e0faad3145eb45a62f45691ed137e0216ad117e164999f5964cd9ead315f31d23a979be2b4d537df2eb0d1658b12b5be2b4d507d68b7c68b2ccf5a8df809facd1fa34e5e4784a55e58b35be2666fbe4b523a94abd9615a65be58af511d3d6ba688cf758ed344f53ae5e1a7411ea75b44305a2cf1373351939444a2939b1a3b33658891f5193450d17a86ab44650d344ad578ad2cd0db1b3452a1ae115a1f5a286bac629a25785c4abaaab4b8956d17cc742c55a2c43ead5a213e234a52babd962d4b111aad5f8ad27ca562bd5bf2302b5bf23609961a2df2b57a1964c9d24a582d11aa9c8b5304bd33e229b9888f32c244d1659be26682a6be40aedf15ad5b1cd42f5396f8cb28c3a97adfa2c8d9afb0af7e9322fdaa0ea4898ce36084f95ad3978c53044d95a1f6ad6689b266ad16a3e95ae360826d833315a930753056ae368abc50ec67589898a3eb54308e11f51ac150e66bf0c54c893688ad304c5999f6d333817aad7d87daf4d6d30c61aabd3041d4c6ad69ccc3456220c730e67934d5a0c639ab582cf478a096a7db1423a7ca2260ab56acf09ca3a80a6d7a628c516280af496b355a2242f6029b1293a9f2ad60ccca186aa23634cd8a0cf5718a3ed8c56a033360b8d46ff)
(k 9 15 0x3a499a3c99bcc2ad922b57e27d8adf1fa4fe864cde7230bd18aad689bf2f071aad8a2fc51b143c546bd3e85f99f433cd161e34328b390cf75ba42f5a6fd3cda250c28526d5286679c6a33cd6a2142f4d1315fa2fcbd315aa7499c318ad678ad2f5a68f19e62898a029b5e89b5aa8c669a24057a5abce66ff1aa19ad551a5e3d4d515ecd6f899c7499bd5e61eb4b11ea58d13b5a63cdbe476672b1eaa28d19f901474cb23aa2bce663d45e966cd0c93e8b13554259abdbf237e8e30d5304ad1a2bd69cbc33da2504d169a3c304fa272cf38d6aa31a2344b5678c93047d345a6f37fc643865e2bc90a66e19485e9f6d325299d0c579a6678b1162ad16217a7318d5b1d99a3c3165a698b5678b12f4b50ad94b0666a37f851b4cfd3ac5e9d67eb7c6fa5f2104db4cc1a69966fcce470d139404f37e8cf968fd0d586c845a9be17b632cc9334df72d0bd59926698b50eaad90886b2c8c9a20c6912f61adf91d155e4b4a7cfced0f23167edf07d0aead17ad117e67bb5a66fa6c6a8bd688736f96a32c68b7e46af8e8435bf2310d2961d65aad658ad15aed25b0d60823ca38094b0ae7556cb57a4840cab32f5bf2d62bedc218a1e7574fdfb4115a3cdfa6aa2c7e896afd7a2f475568fd2b4bd9a86728c9fa96fd4b58a990ad355824fc3a8f328d3658c75568cf4a9ab2d5e8d328c699472d62bec4758a1e667d2c79cfc9ca3a79b4dfad12ae9f86728c68bce4214623a3eab5e6cf96ad5ff11))))
(br 67
(br 135
(k 8 13 0x5f9d660a0c7485abad5a5f95e9317257b8c8a9da7e8b93b5d20ee30a6cb960a22d317e5c9d61d6c92fc6aae5161c68b3ad8218252cc4eb1d26aae5a62227e9d2891aa74a94749aaeb3055e531fa5a93160972172e334d3e08d4a95a630ad2e4b293578fd3547ea4a7d314929aa7ecc57e670c511588ae4e655963125669cc35539a0860c2e4aeb598d53a494a32fd1fa30454af5373122a74915316226aae4eb6989a8f16aa4c59c7c6a8b3609a2eb0ed88a4a60b8424b354992559b355e8f02fe167c94e661316aae4449d66493d66972af0e17890abf49876a95312e4eb6986aae4bf14a60abdc61c725504ed126f90f1758b5669db3d2e51119a888ed5cc2d671b121183196a8c1314d17c87cb16622d45acf4d5222ed5c82e5dac10f955b15c20d15abe4a09637691b2d4fb7cacd9af3)
(br 141
(k 9 16 0x12a3e9827593970c944fb14aa85aa7e9af50f117f41758917aab4304cf568b328c609e2988cd3055a64ad498c94489827089f98bb66a3b43b4e1348a313c60abd1aad19a0e6ad34899abd1ac91da66860d15555649d57a7e46324609e270ab4648b53b8b3a797e334e1568dc59992334e15693c14f4ab04d34f8ed488e129ef114f46b055a1aa5a98499a3592af7cc3428682335f2768e9254a131467334afb188d284cd1823c4a166abc668cd22ac157d553e4d4ed1da66be4152a12fcf15799b41569194953d1164c95278abc33d5a59b3491bd59230462cc464bd464942cd79bf47696a6a8953b4d523eb55987e95b412d4599d24351256bb68a12667a2c5693eb50e623672ed1563e93d5a839952b576bcd7226462ad4ed70c442557257a2a768b32e59a7a866acc5f966795a8769eb190ed2d68b1129a3c6b2214733368b0d4b45a99a53541759eb155688a9e2b916a78b347a97e67166af1722e4bd78838bb54222c7aa657e9108a9f2bf48915a0857c34495d6f93b5422cc22d7e4548b5aae6222f475c552d445e2adaa8569729f246af15aa3166568f55c97af10c53d5f2182a32cdaa708ad4ca84518a32bc6759857d3cf5222a0ab6aa22a768ce4555ab39fad6730b11146a16294cd7c862c44f935522355d234c628a55ea8c919f2af3e87aa1b0b444399a631546324bd3055f4f4c8d30e642a2a3d552519615788aa94c94fc8c2fc5faf69aacc2c518c93355ef99993b19a5494a2a4e10cd2becabd348c94fc8c384bd5fc2c609563d5925f851b04bf328bf8a8af17ef569be64a152c94542cd5e4e5155cb54156772fe9a4555ac522a4fe4abd1451a55efd0d55c9452e53d598f11aaa15185691e59d84599471f57b368301)
(br 117
(k 8 11 0x23c9ca8cd528691ab428c68a366aa094328df211556982af28290a723e64a2f4c58aa8e47010a1b055659943578d529a928c19cbe5463a4c115ead0c1ae945a6a4aa391c34579464e4cd16ad58c8bd3542b6674d267430ad6095e5ace61a16a5e880a345fbe541a1ab45a98a56b562aff16a455d22fc96a8e4a43478cb5190ce45a5a57c542fdf3255692d17ac121ae91424cd7f25808b31ea2f4509c29f88168ad65aa30a1232b5598bd3141961a8cb5492a1ab551b04355825e8ad19c599a2a35aabe730b)
(br 105
(k 7 10 0x444456aafd1eb391eb01222f31aa2bcb9478f9518b511259abc96ae6224d5113e4b906ac456a147015e9395ccc62afb1aa9c8c97e8f317a64bf45c8faa096ad58c828e670117e62862a8c4d946b980b544fbf42f5822e5aa2f468b051e304bd0fb4cdaa5eae547398a8fd242d51014d93f151327d8fd68a3c67a8c62bce22ff)
(br 87
(k 8 12 0x2cc499668f1118a8f59c87ac550b568bd306020d52355aff1ff1120256c2d17430d18a83fd6a7dc555a22afb47c2d62b0b9c8611f715142cd80a8c7c8731e29cace2226ab31f29ab362a21b210b5448fd5286ab8d83190d188941b08fd445439ac55fe4552522b113f488921868f121acd7e8fb4345299a7095c529c2669ae2acb91d8c32d663e465ace2226a88d162a7f894a234320227cd5888c932df2b32220ad4062b4d7f8f516aff7ca8e3e22a9285692e863c51eb31a25298216b1959851566b53ee2a3e51519ab378a8e174b12532df25162a3043355a1a3391f26aab56a5fc55fe455011631f3458ab2e462470d4651524a28aad8ad544651a5a9233e4c150ce4356325ae4b01858868f580997230669ab01a69822d62aff21a6a9eaacbe63f33)
(k 9 14 0x17e53067982bf29c2c2b4b94f9153d4ff5fd0c5c8ff5f99cf30ad1397ac8e2a48e1acb0bf24e162e4247015c9feab04a4f1455eaad85afe862e5e73f1298a8b9888286328aad5fe08d27e9a1834d6abfc989ff1104069b2d66856ad5ea29ab5305fef98f81a3395ab045c97a459294ebc4688fb2d4d156868be5291e22b5f2d518a2b56a68c449885ea6cad70c96aa1f71117b25808a118afb2622b5c27aad4d19ccb61621b2314a67c2cb19c27abe414a7cb34e17d8891ea70c8c13ae13d55af950b148aa463fc9cc2cad6794abd1aa4a52d858f5356325352948cd5868bd14d2b54a5e9aafb8aae4629721157fb54e11ea7fbe55a0cf859fe7ca2c86a74859157c99e7279ad443486b86463f494c34f910d5c9fed5508456730b434314ad8abfd6ac1999312827cb347c972f526aa09aa7e85ab3dff191727085ab14cf7fc448894d7c87cb3480b845cbd6460c556ad5fe2f462bfc2b4bd349012b5aab90fd4e4ada08ad4d5aa314ad7cb35f71520215266ab460c042b56a7dc443d5a2263193d56a7dce65a1a3110b57f9eaad11a19a5ecc5415a9f7398ac2e7ea3))))))
(br 59
(br 87
(k 9 16 0xe30929330142dd7431117da3e85a3c319c6a58e387b2c18e862f6461ada614146d3448af47aa65c71b19a28b238c87a99a33636f912529ed58dc8e0246c94b04929338f93334e36f9099ab546658bd24418e8ac96f9018dc8e1a3c53925a3b4b53486f9397696a7338d1ae10bda08d338d1a46cfb38d821c71b7c8f11a339122df91d16235f28a7a96a4a8a2b4c6f9cc3f6228e94d1a38cd33a8d338d1b1ea8ebf556078c6e3afd06697aad23e3b011aa0e6bd12acd5691e65c3c6a95a47873385970b528435019a839d8c9cb8e23450c943e1ae1608df294ab1966fb85530c132d4a304cb469420eacb304ad5a88ea8a7ad34a69d593331822168dd551d65b8c47b4df221a436866328617b0d9994c6a8ad8d8c947b4dd60bf6a95a2033960c6c4ceba11b0b3f4fb9c8952b4a08876378b2c3b4d58885686348a34a2b261a4a5fadf9195c1f7219a8cb8e9351c669d162223ef54347a9facb24a7e9eac911d7eb369a46c3c51232e161cca38ed347515a43d96e15283861a7ecd41d4df1ce8a2b46fc35c311608609a31b1922b59a609be10d97330cd7895619a953456aa338c2656ad37c8689824cc6c92911908796046996a50b46366110b769fa344fd8e8fd7ace46585a9a27526636f11fa3f50d3a932df91a7c65a224651d7e91d3f4868f52d4758ecce9a4746499a6a9972d23a749aaf14844ce3afd52896c2c3f63a4e44a95af188d8c86856b56234b1ea4756a28d9a7eccdf22325acb4d5232fd0d52d6ba7d864ca6670d608bd05ad36ba2d6730d078d34bd569d31d16a436ba2d4999c8b578b55d6ff)
(br 117
(k 8 13 0xb921ab521aad12d4bc215924ec955a4358208ea3e027fb246aae4305258092586af43561ab569a6c6f90b4c90f33c3c65b0b568750ad3a99e8d15a3c56a2668dc2dea0915694e1a9945afca19a691a3634c9cc8c7ca3a216831b8084c8f95ac344590a9c9d31d7f84366a8e85ab55f2d387aac91860ca5233e51d8f91916b1d1391e29cc756b1f7f8e1156c515a1a53a528979f31f43532c123624e3a5051d8faf6022e4a09a2bd15a1d4e12f63a1a32d9cad616a3)
(br 81
(k 8 13 0x8da848db1434cab6299a34cdf6aae44bc9f4761a4cdfeb51111231d42e5a244ff69af4315c22448b1cd722d4bd202869fad34d8265ea46dc2c511d1e66669af43c6162f6024ccdf86ae4bf230fd385565a8ab18a6ab4d721c2ab16a8116a99398c51e2b92728ead5fe89055c6dfa0bd2d6671d7f815abd96bc416ad1236bd78c76162acb91fa3c6661ff1f2630b4765a2ae36bd80a947d9567f8e12949b3fc4748dc35e2cd5887fa847ea367faad8a21a9b0c534e1af503ac3636cd3846693688c743365aa59a647666ff5abe4868fd16b0d4c9010c7114357a236fd4054a1ab011ab0d5c85352599c35c212da5c7c5352986ccdfec1)
(k 9 15 0x79ac4b52e448d1d86b2c2530d0b17487556c75febf0335625cbc4bf2d53e32c1d42fa65ea53460a46750858eb3d72bf1ea24d72ab4583c55a2944cbe56a2b4b567a4c404e160866bc476a85721d30b4356a9f19e40450a447eab5263d47ad34cf1825ab853ebf0c1476021db0d4057224b017091d3cc80be435c8deaab39c6c1f2cb5a97a4cce33cd821fa4f1fa613c45591e73528ad27c2c6627cafc4cd6a15acb2d5f29b0e63cc73558798c28b0fa74a145591e7365a963a3150d13e55c74659e63c63aa51e6c11260a53144dad63acb99845b55c62f51d355e7315c82d4c14da7c5f8ad2fcb93153e3cce3558bf1c6ab0ed79a7d825b0c58d8c5798a50f37c94ac54f8ad46d7e2e47cab492a9596737085aa4c264b12d5f252a6c498e33cd363e4f32d8f9264b90e17cab4f339a7d9b0f0386ef0f1f687ad5264d82e61a7aa427ec8c7a886ab5c283080be5ea0f31b70a4d7e29462bd44e98a64b842030f529f2cd0f9788f53c91d648285270f66ac48e8738da2248e1a1cc39bce1eb921e3d6463a4e1528cd21ed17cad43cd36404354a30d5c879c444d8e70d70b053edf08d3b4d56090d3f4d558896a731111f0d4944e5830f5e90d21f115a8bd10ab12b411ecf568fd354f35887ec8ccf5e96a9b8e82f5a25ac444d57a2b48533e3a22dab0123a3e916355111ab1d5ac35722fc67ab4475e66aae4648c933d5a46d7efd0ed23a7cad6370d7a83f666670fd35445b061a1f267bf4d58e94119e7ca5ab5346235717a5c9114347e9ab1960a3c99a3218a5eccccf8e8fd296c588bcdfed3))))
(br 51
(br 87
(br 79
(k 8 15 0x7eb24d52033506aa6cad8abe45c9366895a44c4487a164550b7a8648d15aa044456a649f48aa16889194464679a28599f4294b559972295a281192898e89b166222b55ca0428ac1568fb5c888982b537cfb4da344555a7a8d1528df66a24a34d14a66891966f16a8d3325fa024d5b1b648ad69c048c8c98dbf64a2de87bf5f623701232fd6f846ce66f9e3110e666856be5e30f5acec6f9a22cc689bef11da7e86897256d162afb3c8888fba68fd446461e2ad7c87d1e2ad1e288ae62acb3346f9dac1469a61f466982ad2227fae41f67cab5263eb456a7516a24660c05aa7e860c55fe325ea14691be464a242251a102955ac559a990c11becd3c8a53e45cc5437d124552acd3051a3e4ad0b946895232b940b056a0df6693346dea8916a66acd92e1)
(k 9 15 0x1614d44089ac754a8914a42ec22966a9528285a6a991fa1e3238085eb443e912b58585e9c266c2df6a31121a4fa1d643d827d58891a02878d5858b3889f4fb3a8651f6792168922a88a167d4ca6c1a2fd23b018d9551256496ab3172e9879f61f6345e2bd1f6cd12a569a244ad45995ac985a4ca0a4a689da48e3213991d14f508d4e466a4b41a2bec688b534cbf7a846d6a7da8c7ab4eda0b52359a73b185a91b39a2be62a3551b4b4254e649bf490b8468895224d17c85ed04569128d11268be5f74588833592931268d1458a8ad2964a1fb3b5e99b4122291b546686f936cd4697e698ad1be6364be6035f1661d22d4c96f996a5449232ccbd1c25ead46097a529e52a0539dba48890b4ce9a7d07e8cd8aa55bf23468c9133469336498c2f5127c94a2e5d6d314a5e8bd698d53f485c959242c3c57b112c7157dacd1e24a7ed4c48e8b113ec649a61d5222d4653e8d33047dbf512bd10f266649a691bf43264669c44fab118222a7cb2cd50f9659826a8d388c7d6a1f31f42d23768d51016a91560d3491bf47eade788bd5162b113e9f68d4d8d1222b511d80a227c8c959c6c7892564874af4e15ac2c929da5a9d2184ed47c3c878893e46face228abed26570a528dea4e52d0d59ca5b018fa4216b2d3544c9a2fd888fd13651926b51fad18c8c91625e87334d52789f4528e9498bd5f8ad3f5a6d10a32b51a22278d347d4d87328d123543aa9aa1ab526b58e8bf11a5f9a6999f45fa647e9961cd7e444fd69b4460911223015e9636684a91a5ea8c7307569a4d5afb1394a9322b49ca5489518752231d113394d9113543eceaad49ad62aff))
(br 79
(k 9 15 0x7ac2c88a422b4b93162aff0cd34616f10f391923474e18a8f33245ab14bf1e6b91a25c9c2c13991542ca69e71d4d87c9aa15b414c9c21aab91aab52fc2b546c1a6c542e5163a9e71d7fccc7a99a16ac5708b938622192a5132f5132cd7e8528c570868bc59b0b1c2324bf3463a515253459b0114a2359afd19a888a517e64bd464b35fb632f8c50d178ae42cc56be59a4443ebe5a2b515a27acd38566c91723e5ea70afce60488f2429e2d528acda0866952c92fe4b01059b35e21272518a56d0592fd9dc6c049ab5931b808c12cc64966fd8c8c5192609315aa6c5ab84355f6789351672d236f35aae6222cc629823c4fb5c8fb1a2f95a9cc2e5e25a9317da6e2adf1e63cd7229a4cad479bf53629ab33e442d6671cc42666a7cd8c4c5fa26c5ab45f2f3668b90be344c52e4e6445377119a5c90b25b530c95696a5cccd374d0a51aa795c8f95abce3a15a62be462a946297226d6af30796f91d465115a95d8facc52856a9592628d55c8953145698adf668cd222b95aa4e763cce30be9329a929722e65a4446fa229290ec660a6c5a8c58a8bf15ac57c8c52b54a7370c3c2a5aa3556a1fa87d34f306abe61e2630f465fb3b528b331418af387878ab5faa51621e2a6b255a1f2f35aa6e3a247010f98091d3e62ac52367e8ad2662abf2d5ea3045f9826896b190756a9fa62c445a98a3a8c579c7414aad6096a344fb4cd8a1f668b041f55ab53a941534988eb1f4cc55fed3)
(k 9 14 0x80bac2b94ac11fe6084064a6acc5155490f1ff154754abd0d146860c554a0758abedaa445153457ab90a92c63620c37aa47099a52ac449889295e6b987b2c2f4cd4cc7599ad14687c99ab11feb90ff9990b68af5e2294eb304b923abd03f4f1529f31d1722b5396097b1599bfda62f4ff42c3057b110a52f4b1b5572668349aab915ac10d58085156af5ff157da8c3b6362a476a4acd26c2e4cd788e113d92b35931b0d5314cd87bad261931b0b947602d31724dc3c2952526602eb8f91b10f6089964bae16b30ad0b12d47cab4a587ced262d458bf5112c699c3d363ec8dceceb1f65710f5e89d314992f5c23ed0f464816683ee0257529d68321e7d8995aa6c8d8a526c1f2b59db345ce9a3c6a6eb8793b26df69359b7c2b860ac499708f53fda62f4f521ee16f8569330b75846ab49187caa6028aa16f504555a8d3560287ae42b602878265ea8aac4ad85bac47515758469326a963151522c55b1d99bfd161ff3322a60bac609156a8d52f6221fe8eac5fad3266df0fdad91d99a1632c58b04fd2bc3d36bf)))
(br 43
(br 87
(br 71
(k 8 11 0x9ca3a2f4d180aac8fb245e8f21b51a304f93ad93330ed4684ab46227f8a53c4a11ea56a3488b263e182a12523aca58e90f4351d7cb26666319a3457a0facd2e61e355150ab234da21f153caf4b211a789f55a224a50f528956f93ad9293075569ea8a87d6a8d506ac0541a69f43e8ad294c3251fafb64868bfc3f511a2a6a92a24929faa5222345fe272d18ec557ad315a808a5928bd6f8ed698d53f43c90b30c95922f492c2c0eaad92c34409925e9393ac44a2c55f6b3)
(br 111
(k 8 13 0x4a913231425a8fd1e646b3166435013ec5fc453a26aa0945385f31514d54df291c344e4ea4fc447c9c23e5023054b014a875475012024e8fd4054281142c921a7eaf48aa02a5448889358a87d285f32b3ed1f22a868fd6687ea859243450bf57f23469cc32501a19f619a90a8b0d08da2846aaa7db1c542b4f515a66bee2a11a649d5295361b6f91a2c6895a0b3569122cc743855b3586856afc5055ac9808d12ce223e468c445ec55f693)
(k 9 17 0x224b31a31514d3ac5ac5526e90e34581fa7ac6515948fd5163a768f1456227d49ab442e4a769fa3fe2ac1038a3460a247e9156088accdaa7d4d8e93ec334fa7d8711e266a2a7d568759f5aa17aeb74c3d261aa608d5304fa74c3d16531a22e449afc49af4b3748599cc64a2c38885a23453b4fa935683ad153ea6c7696a254b93c8b3454eb3ea4c71a2daa1f46b1c68b21673609253444691525452a248d399161c4668eb7892b8a9f526ad1a25f887bac735eba416b0d455fe87b04a75708aae5aa225820915f91568ba4998b57fb54388f12525ec54faad4983a94a1e4752225364ab414d5a454435d7235cb5415b1115b0d309355352911aa6957458ab0517431aa1f59a455821da5296aa115a508534e16497aad52a246897a748bd568b560a547489f32499c05825048fccced1f26092ab556a34e619a7d11588b446897e2cc87a02eb5eba422ab53c82cad57e0f2613b52a1634d0bf7899b3b166bd3eb546496a224e6494d13894d22abd2763469a3c46aa2b115e964faad49878942d50ea6683ad145069a444ea5364ab48a895284528751f51aad3184a984a64044a95b453988d71b05171b10219a8abb5121e4fa1da40878c44fd454fb634d821e7952a545588e9faa121ed14847db854a8904e94ab58e8f92961e1fa88a664464a7d344ed2d4fb3a8b564a0490a3a888fd3d515a0874d3d6a769f699a34e63e5152942955b3b01aa362a7550c21a8aa1ef94769a3ee533311d1e3111e250be6364761ee322244642334a97ea7215278bf50d8d8fd29b0d998ad1d44cd6f3ad151d17127349554eb638ac8d16cb)))
(br 111
(k 8 15 0xf956b34e11625c9151270f52a3c126cb7a8ad1f680a1ac92f42455ac17085e992957596348c80bcd722f4f51925eb84b1a3645a9479ae45c90d2b5c2c110164982eb47aac2e48aa1a80b84cd4a9011124195b0d4e8eb1f6cd498eb06abad82ab17af11c2528bd489e31b22286a2afb47acc4490a4888d1827590d3f646851fa5062a43d3a60856c75154347cbd63691398c11c27aaa44550f305c2950ad7c8c187a44879ea43dd69d418f915a5893b0f2027cbd43c87cad4509e61ee149afc59888a1e8ab8506196f52e420c8659b849610a96843e5acd3c886a2287b84cd2953a21a554769e4a587b8582830fa3ca4c8ba7923202b324659dbc2d4c587a4e762b445470be4ad2859a1eb1511566be48aa95a2b515a52b14435119184765b4d3862a52ae446d9ab310d1f7115c90d21afb70b04e69f)
(k 9 16 0x2ccad344324ad7ea02a519656b84cd0fa688ab7a89370afc15acd5a98a255823857e38566182b51923456a5f94c304e95a8a176acede19ead3143362a19aad7c99e3e5a252ad470b04454f97a9c267afc708e140922b3aba7c0e141b2c304c5708b12b59a5cbcd3e18a65b842c596cd08979ae470b051e2951507cab65a5315a15acd142a55a98b1b0d11a2c57cbcc8e8e95c9c2474f94b44ce629d658a0a4a5ab8636bf39c3c4190f7987da94f52e5564752315a868530b529bfe3a8a87fc55834d0fd8cbcc3f5011d4306033b5288ad5dea2359b1b0ad2d4918e88ed343f596629833b528e9354c123c7194d8ab2c60bcd730f4f8cb162325829b0fd4054a66c6c528fb5c87ea3cf31fac14dcfd9e8b0c93064a4590f6888dc050b21a80854b26172559807380c9592ad0bd80a1ac10c11a2ad808b586aad9e09294d3a55ba42d44ec9506ad10f24af95a98a2d49b2ae1ac15fbac7691620d662143b50621a88a14a6ad0a6c1125809fa2b47fb061a88d5c4298256cbc5e8b97a9da1f67324ab17ebcd361d6444d17fa7468a443c45ea44857e842c3d826a8fd21ec1356ae97a6c97a36935f826e622949b8ec3d2f04dc3e622ccf9294cf8e8ad435ea4c4f923a88d3447ce6c17fd5c6883f55a599cd4a0d13b50a569cdeb1b0ff608f55a8ff62bcd3e2948b14a7a9fe405d6ad0ff5494a22c7594ad155b143550d2b5d67f87e90b0f1ff1552b04529fe244a90688fb318793d36bd0a5929da295f6b30fa3fd0f4590144452c74f50559d55b15688429ab1115b0d14a3fd5b157dae51ed3)))
(br 87
(k 9 15 0xad24c295124693242c2955a4cb8d16344bd0f25cb5499071a69325eab5271b13215b1543c71d349945b2c88911455f6444494d18ec0466992f98d88a98c7334e3e85a3c918449a5414d51d3987d9d488a1ac90d59ac04d62032321f2911f1d10d94a3ab1998295170f050b55170171880a1e5162b411e28ac743acb386a02294eb4d61ed508f87ac5261668f09920546265c68b0f25a8bd334d1788b364a4c6097a3d5329a9010f145532ad17a669eac9b09ce163f08f068b7c8f7c9d45048da285ab35f2ad8a8689637d9d42d53247ce346926ad1aa1cc9356b26223e499a3e5e91f46888ad4f13ed26ad1324cd1a4cd16478b349b261a117431822351f4c93319ae34588a9ab1149c6c14264ccce6df2228d9f619263998accce3e8f80d7c749aa568e92b48ab04e623aa12d4c9056c55114756a6494d1615b15060cb622355011aa46ab62a3545299246ab63a8ba183aa5496a2a9923a9c99256a348ea8671a2d960eb69c7c336827d83a5e29cc7456c55a29321a404609a6ad8aa3a1830d1ab1d64ccd1eff0cd1665cb54ea3e8e21f54a0fa3aad5a2354a33c8a348c51c2c3d450b54a90d580b342e4ad5ac569a3d4cd4c846b2c659156a982b93accc1c5925c83a8fab568a4c8a8b56899666b8d16183331aa4e51560d5c668b322ab96a91560c6c719ea22c7daa8c9528f538cf2cb1ea22b23aa91526ab33cb7cd69f)
(k 9 16 0x3edc2405727583ad2a45c5491c36b63ac9693a3e582738faac344ad3ee2a5551d17a70ab61a0d540ae602a307c88d475010b52b5c2f939c6d5613c1a2852b636eb10a5ab4d261f4b5344f31663447d5ec041a25aa34e6ad1a21f49e830ad709012b59a106eb2787aa3a56c2c5e8bd66c067e6f51b3c4a4f3475460b9294e70f37c2a48569aac808f314a5e919225ab01089346031d5c8bd3cd9a14ac514ab97a90175a8e3e10f5c9cc21f2559bac42b4c0cda09a27dae48daf6021cd5a2027cc6de675a8d261727321e18264c95d6b323a5c9297a9253edc2304d175a8e1623af119ac9266384cd8da8c7f9ead307cb064a68bac3ac8ebfda61ead1495473f67a3c47996798f37f8cd1c60eaf15c8ad1aa8aae59a378d814cd53ce3a8a91560bfc4554a2a5155c99b1bab8831c43850a789e478a2a16a78c6e3a2acb53c5155c90b4cca0c6d157090b455330ad2e5e222a6f1f56b1b668dc8a90d44478c2e9f5751862a3c7d2aef506ac74f37f8a6bfe2aa5698c530432d6224d5a598ed3e4569e5e6cd12679ae479b4c8e8ea24e7638de653465a4ce31daf35ca2e1e13b219bc4e51591a2c33491a2ab9aa879a2ab93c9ac378b635ccdbe9f)))))))
(br 75
(br 171
(br 135
(k 9 17 0x15321694b8c9491d1c7099e84db8e62f310910d84acc4c5aaf3908e121aeb0f30deb34a98a54cb386c24136df4e982849e73194d2c3e459aad531e6d50ad345e60d2cd0de95598f94258b2904ea1478a22b55991e6a9113c55a1e67132c3eab48f6890962c746a8ed10acd0cd78ad4668fad5598949570962c867a4b51d2424263a0693e51d84cf566cb8690d0b5419125fb540e23ecf48916abf65a4c8e87cb14cd4742c52a62bf65237c4abf5e21325ab2e1a07d9eb35aab31a26abce633b1da1f27898b3d436761e27ea1b3b988e32124f531314d17ea1b3b968692aca495a2fe6262915315a2fd17ae9276df3ce3a37cc515b551bf311be3b58262cf50d1826fd3e531307f12984c2ce63c484ca4b198a80a130b2ed061ec94878ad59a84b2d261faf922a76ca6263f52944c3f66a34652cd028532cd9a857cd582889110e7297ec25c72b)
(br 137
(br 150
(k 9 15 0x18b114745da645da3ae9272285925db04948ada08b58888ea22750ed60cec60ca44cd5ae12b90b3a4fd378e918ac10a5324e1a085d38666ad264709824c4c5889d2b57f99c3fd110df0b4c874ca50b476664744a8fd62b245255a62c2c1bc999cbd6823d5da2232b222c984a3c7fa823850d94a3a21b294754f504d12c90b176ff9c8ff0ea5ec75fa2132915a62a1b0b282949c2ff6085ec34d10c145886d3ceaad25453cfa70b16227b0fa2fcb34c8b3769291e286b845ac455a15abd16a1bd32b39c84b1ec5724c254c55e93356b4c3f50247a1ab3648e91c2f517ad18e8a131488870d55e2ad1225287d295e2fd16a264e15087156bfc4a5113e99a2ccad70c35772f10d648bd18275324609925eab4ae1275f23b2f1ea708c91d55e508bd3855a575f87097a75ce45eab47ac7566df0bd0b56493d2b57ab32182b99215d82af45888a822adda4456a951eaa11c63d6825aab47ab4576f3)
(k 9 13 0x1292128683dc34ed94b04fd1fa3150d90c44436224363a2125794b7c4a5ea3fc70be62a7e91522a60cce1b2f1099e9ea25f3d4cdfa26333869093342b66684bd49cbf4304df9485fcce5f0d24215ab5889fa6fc76aac91768e9e62b4f34743d456c84cebb7f8f3719151bef53f47a97a7ea0c769ea265fabb0f53fe42162f594ab47e9ff1d5f890a133d1ff1d23a3fd8afd0eb94a3af5648c1314c91317e8d1314ad90aeceb55d04294ab84848582a57ca3a0c195c25da27290ab5ea4242f5822d3294755b338682447d29576b4aaaa0cc42f4fe5d9554e5fe1927d86cbc2ea731d7eb4c8aa1a283211eb290fa5a9a31d28a133297aa1a0ce55ad45abd63b390f58e838aee2a0bd3eb4e1b2f5681d6aaad038d555ab512f4c96b0d8892914a6888f5ec7497c35d22ec5d8bb288ea7d0bb978d30a569aee62992725d838aedf213b395e9153d63ad125e8e9763e45f97b1d69ccdfa1318e91d7a91d4342b63af53c9290eb1d4eafc0ea3a4d12b57b1d1eb292babdbef1))
(br 133
(k 9 13 0x25f150d5a18cd86c845262a15ae3908f53fe3b412560e13fe670d067ab4569ce6684bd6523343fccdaab54598cb16a993547f99a70ab6ab0d90837cad90a13434fc56ccc5e88f70d063ac91be9c8af908749eb4137e52354e93d46a99b2115a37e027ac767e24c2b4bd3ca8e5e354ad176f519b21176448bd4d9ea56c54659124353621a9b34c76660df2d4e6d515a74af4444ea32d422b4d537e0233cbd74c744ca024a51d56b3439899ca4fa4756a1cd154cbd656f124278847a8cb338e7e18adf19733aa86aa6c6abd4ad38c26d46424f559cbc35470b0536424f565cce9215a7a936a316ab3196569ea1aabd1c2c12b5373386886ad475b149318a498eb5999437d7a62860a2c7fa64669c2df18a5ec24cb6119a304b57f929848c1314b570b8c5dc9612d9a1dc590b24b709450ea5ec744596ae157941404599165ac443d966597587b0e1a09f441a6460a2c446aab57fab432c33dfe78ab4b8b563a28d4142652f5a1856880ab4c53a878b2cd550c743156a4c9aa2655a18a809cdbecd1326797b091966abd6572d)
(k 9 15 0x28a8ea530945434d2d4251e3f4c54344aa1a2544d9f57a6a90d5a89aa647d2d55a212910ada085d99d3e7d62cb6224f44467ac54c498bce42202c5049aeca3968ad1927d425a70d2a6ada521e2a31a2d35e8d32d5e71d0d1314bf498bd3144dad5462f4c51aa62cc50d69c442fd261f4ad23c9b3c4b5519e71597817ac1698c15fa4433ca7da4f9968b12b66969ab4245a696aec1ed5a5a65e58b24142f3668c16283bb045696b4d1aa608cf5355a7b29aa386c842ecbd1c6c14a8a52f5361aae36294118a609c55a254891326aa1aa1ab46a9823d4cd2827d3055a3b1e69b5a8bd2ecad7882f6aafd0737a9222f4faad1222b4fad518a86870a36aa9894144b057f151a22fc69988bd3ce7a4c4e918a5f97ad5a794128296cc45f97a568bd39a1a5ad54354ad3d8bd2d5474f4d88b1aaa11766297a568ad648d12d43a96abd5fd5433d695f67e2fc1f57ed53a43aab53a17ad52b5a6f1080a846895acda6a5279d06b63c42b4d32d1e741a1c7666ff1aa4cc5295adf0f33f47999ead689bf45968d30d55eccc5e9962955ad117edf7885296a629c72d0cfa2cbc7a8a562ca4314e9345711a237d8b29aa8cb37c2f602688ab62bf46297ae996c761214579c24809c60e3aaabceb7cafc1bf1d23b09a99aa4d5c6404579d639b44d50af609eae37ccb45797a13639c74af7e9ea4a5c62b4d11a2af1a256badf2f18a8fd3cc6ab4c9692d34daa78c74555fa5a87d6a8f18eabc4b5a25abac6493d4557a5a8559cd8a2f4c50673ce5a264cf3cd3b9ead6c2344c5948d171c26232b))))
(br 179
(br 135
(k 9 14 0x9abf4b7a533937c3351e304df868cd6a94d4446aaccf3988b31e7312a632d6679c26534b113788b36a9c6354e33d88ea16e31d23c4e37ec4d1e1371538cd505ab34d17193d6ac748e9099e89b98ca5e73f22a263154b6161fb09384f109ea62cd3862ae3262d5a09154648a8df3ce32e10cb23ce3435fb090fd71a1b139a8fd1d3131c2385093d8e16fafc6a9fa748ad1370d1f6fd3548a94ae93d9094791979abc435c2848fda78a598b2e5221aaf17e26d7a6292917ee33d91efd17662837a6c4d9ec8f5eba46297e142b157b54df14f3a9c2cb1aa8c86895ae3196d59ebce3b330cd475666093d4c622475134c5fa3ad0117f316a8fd3546897b1d3ad13748ad30486abc8890d749fa6aafcf64e5411c7491fa7c9da688bd16ad18ecf494866982fd718b3224e36acc5e62d46a9faa50e352499c34ea38de615e52ad4218b6d155c746a94a4c8af2d51a252799f4869e2b51e6d10b6999eb348ea2a2ad8a86b859723)
(br 137
(k 9 15 0x1193c5094e43d91e34509a187ad0d9f2d2464b62211f3b48dfa14147cee7225a8aab4a2aecc90fd435222b5eb3997b4c9c93128b1d15f391ea688689655b2da192d2128f27456d145dbc65eeb064c25390f156c56522b51d15ac996894beca2c64628c54c87ace51d4091d2b57b2d3c566df0f334e2a4663a17a6296b114765a212c923a88c64849eb2d097c550b8c864977093d50b96d851e42539273234c43b4d191c7418a7d26e2217afd3d672384b79d2b0a17115683d9befd13709648df3a46497a68bf51133e3b2d4e8a0bf4ed262689233ee2af35586098afd1fa8aa3af3718bb34450592688e95d99c85a223363a3f4e93d6828f10b5dcbcdf78cfc3f4cd5898a3f4df5e83b6534f384e3435824a47e9eb411be314cf3b13a60886ac486af5a72f9c8cf8e84257a2d61ac137c8694262bf5924a5413e471a1c6097a4a592570869fac947886cd5293d8fd0fb0d314bd0f17aa1ac997b4c96a3a182871f44e9823d65ae11f67ace652060d5592698e1969ee1a15c7a861649ec2528e98592630c18c87d9696d1ecf5685690b748e37e99c869c67b08946446932e33d5fa7492d42c7ea72f556a3c6688fa28c5464d1216ad94858bf44992d2dab5e231423c99789948925aad86cbd7733)
(br 145
(k 9 15 0x569d2eb07b28e9e3c451b56821c655bf5a33f03aafc68abcbd7ea5e1aacb2f5e7330f31dae1336662b4c13cc3d51d334bd99b56023b47d29a9fa949994af30bd405aa9db34354bf2f6661ab3360858a54d5295a7311e2719aa38c5f97ad599c749f8a3a794b1c73fa0867ac46ab24719aabf99bd5fb190e92332f1314a5ea8eb2e663c4a1ab4c11d6988c97aa3ad5131b0b2e5b0b1aa354aa8576ad2dfa1972d12afd28665b555e1f67696a53c3dbed8b2d7084d95626daa464e978cfe3a0d15e96b2d355d71119a7a83ad5a7b0f651d3c1eca332e9675a64fb0a35e9d2b596856bd4e14748e9c27589b5897a1faf53ac3cc755a3f55e7b17a608e14758a3d51d5687eaf4c12b51d4da8c70a3a2bcf62b4c12bd2274b2e670d1f64f4c5292ad15f01998a31970d0fb56a32868af80b56c627238de73d4646089165c34628e3a0a67017090d272a30b1998b12fc2ad02c5a09a2fd28238e7297a86ad04c9a3014a50da590d2b4869c7554053999b2c32ccf948af0af99b35c6f37a8cb3cc3f4f3718bd345e24f480d25ab3f15e3c4d526caf9ecce3a3546a9ec6acbc6a8ad458ad4c91d5a8f168d0c4c96a68a8dd715)
(k 9 14 0x305c284a4470ab4425d27e9aa1ab351c3293d9463346697ae16f8a0af47eca4d579c644397a2b652304bd798d50ad39b2cdf15b410d556cd42b5aaf366894b2ce93ce131513356a722b53f27e99b3417aa321ac10e6ad99b863228cb318a5ea029cb7e22848137093d5a71508aaf6123f5159488e9eb336ac65e72f1e20dfa2bc63a18b0921e522448ea9432caee11ea5d9be5f1be871765f94659941405111655aeb968d53d5090a31be88d54bb8acc438e828c94337de31d078bd55a3d5921d26fbc5198eca44a50e0a343d0d82334f5475aa24ca36f89138462a328095a8726e232d9f8849cca3146599373f1c2849098c878a64bd25a2b4f578a324da8c569ce2b6311996856a4d558abae5e525433ec6f996a1a5e2875956bc45866225e997a95b411d652545868bf9895b710bf6f8bf658ed748a2c34f156d54848ad669094bc5f8cb56a1c5e8df355920e196b3d5a9baaca45e90d708f5948569926097ae121a39b35be2b50d3b4bd749ab1910143519ba9292f5aa32dd215b2d19ef1a1c76670b))))
(br 187
(br 151
(k 9 17 0x4249e921a1a5647d150d14a4359a70bc479bfc79a02889092866782aa733dab5c32185884cac3d56b438a8809facd1faf5444799012b59b1515a808cd5ec2daa23273062b848c95abd8583295b2d5da8c2b62af37f8ad9cc2b5c3230bd669ea1f72d70a12b386d2c888f5898f5849134662a445091ea84c4d3a26c1f680b86223b46094679ad5418a8b384a0488a2a8fa29151f6931325ec2daa3ed2317e56a4c7e8bd3855a4c93d45577137887da4d0b0ad4f4b55191d455e623a8abc49e87156cb626bb7fcfc88a121c3112471515a3360228c73708bf2b57b0ba2879a6c2ccbd8c89b8ab34f510179c75aa22a5ab2c23a56b8626bf1a2569135faf5e232501132b522649a9a44d324852d70ab489909a689f708731ac934cacc3855a2129159af61adf2468986ac854517e5e927153c815ad55a90150dbf0b286ff1e313968d12f50109990c2d130bd27ab596943a2c453a1668f51449946ff84bac11d5e8f32f5aafd15a60992798d112d56bed7aff8c8f53fc4c8fd5ebc6260bd78c4ceb056becd15ebfe2233ca699e5e9f4ed15afb8692d257451fa629194757aff14259962182b35ec361217a7d1ff1917a5fcc4264bd7fb444c9aac5434868f37fc848ea26758d118a997f8b1849c456856d349962bd62ad3)
(br 135
(k 8 16 0x70901344955ec44fd13242d7ae90ad6497a60a742b62217e688d15ec75d244d237ebc452e6a262fd91c3488884aec8ea12bf7e90d262fd60b8c2b5926095e5fb546aa6223ab31771326a3f4d58eb8e7e20c731fa66bc4d50fd3459a0bb88bf612e395a3c4b63a9a8335aa59cd459c869614f9ac342234fb7a161566abf4a7c36b7310c1418d523a9d5f956244cd59cf646df21a6a8b39885ab340e6b566b5416b356691184b8e562d47ea944c52da78344875b55c749c868ce4ea3c50d4cb3488871d567286b8646cb07eb8cd59891d3b4e3a48cd11dadaac5a8fa68b8c59a3a98b567a4e484cf46acc6964b51d0fb98c5484cf498b544253d3463a555318ab8e7ef3)
(br 145
(k 8 13 0x889fa659e66b38c519116591579ad40fd1e74588a74d671b44262fd65834e62fd445e6ed0fd4443d9170d25911434e64450d2194544c6aa720fd579c33d4c68b1115e345566ac548a866a7c913267a2449f0c67eb268b0d35b7c435d228a6b28dfa0bd2bc86b865b1117a6a85eb562286bf6962bc868ad4749d0649ad0e3a90d2b57aafa2bf45f9563d455c750d3c8ad21acd21ac93455e3550d60c842f61a3862206b5ec35928ecb5bf4f0e3579660fd718f56aafc404fb384ae358a12b616af3d87f42cab1ead55193d3443ed2b150e93462280a747ea3a3ec952b62aab0ad3a62ad50c12d62ae379878859bf6322ccaf386222fe2a57057cf622465566b115568adaa9d23c4d58cc2dbf3f)
(k 9 17 0x13978c74788f16f866b550da5c843d4ad518ad7da132d286aa8837d9e20b5a19bef18e86a8e3424f6519bf551d23d9bef1066d0d5afb9085691159a3c9c90938531888ad3d5aaa30bf808a398b7c7a841946ad7d860afcf58488eafc4063a70ab5bf4396856a4ce31668f0e13558223cd55ea8c51b7e333f2722b4e90ea50bf5119687ecb45be6a2f63b39699214e44366a64a728ecb5be1e32108f9a8b5888ab3c63b2d0f1908ad3251d26a8eace5adf25aeba18314b72d3fc4b63a64a748e9665dbc442d21475e21c6f523af19c871c54ed609353b51d7489ccd467c75fa13ad11da9525a7f81f4ea4acb51d78ab47fb16227b109454ed272fd988ab504ed8e85e9dae93f41d57b111db1d18a7aa8339212c91f667a16ad0e93295a505eabb96a3c2da3a47911324849ea85939326232d4753a070ab65b0b0f5465313a8c9708989f4b35ec75e2df1da8a83d5c741908bb12a8aaac568b54ec445aa82ff968e32ac558b57fcb63af39fc4c7f92d4544b5fe849c6bb47996424f3699191ab151ab11020d0967a3c688ae67bce3233c3a9ec5e9fa84a3c17cad5a9faf388bfe96074a871d445fe849ec4453246515445a284a3dd61fe8ea22b54248ea226aa4c3563ae30ff8489d3c4d5176ff4187e9ab1d4446895aaf3fd26176ff1d288bc62623abb719ec3eced42456bfc1e2e98e8ff88aed0633c88aee2623ad14248ed05c63e47ec742b5224d95f1169a3ca09418483457b2d212b534e3a0be3a8aac756aff8883eda745354e38abce7f2b))))
(br 151
(br 153
(k 8 13 0x3ccbd1aa7e8e17dc6418b3d7c9ea19ad53c60315121669d67a88aab4568e6e13acf5aaa322028cb3494bd69f0b06296b21456c2a294f94c242469933c2fd35ea0c6992f59a28ccb7083d90c849ead31f62ecad1da8e9e2fcbd1ea84a3ab50cb33d9a7a9c2ad39870b048e8eabd1465f91d6aac464ad464962234752c4c933dea1f4aacb50170a3aad4dc34524b2ad34f1763ed5a5a57f558694955426ce1aa8bf1c2ad2d69b0d908d34b41326bb1aa73d0c5344bf35937558a85ebc4595e27c9292f6d34f1625e8bf2d480af537558ebfc74a9e708b1868d31a660d3e721a2bd18a5eba63a33c628bf7aa1a991fa254b586b059207d219ecb4a2a9318c315ea86b4c19a3e8ed3a25a668fa3b868185927a9ec63142609625b47b3d5a585430f9949fe4b61a5a5e34f2523251e78d7d7713)
(k 9 17 0x11d919e689b7c89aa6eb10d4445ec768a5ae425ac3268b538485897b2b3ce2ad31fa9ca0290939326523e42ce1a80b86223e6124acf38a88aa129b23a80bfc78967139f9112470d2a7150f34d95339c2459c4dbe22280a7459cb5097591311552c24bf142688915fac4b32228aa124261abd699fc0c97e93279acc1327d5fa74f1899fe0e70913a4265278a7e1553cd66813c62b136f8f33d4948e70915a0fa7dab57a3ed8aff698455095a85ec25a72b44c64acdd69316650d555186295a732127d8c12f536a305f1bd3639ace961cc8ca1a49901232d54a50d5194f2d4bd39b343c50d518e6e125a86a2b136f8a5c642ce97550c517a1ddaaad5185f59d0dd70b1e64e4f3212c91928f0f63187d2da76264548aa32cd0738abd479c26964244d9424355a2b51f136987a8ad8aa645eb4485a222b62ab5425d6cf22a2f5e2799013c54a1fb190ad78c2c264ad2f96647c550d668f10ed2d56715708a991e86d8e1245415b2da1c2c4091f09758849fa4662a1fab39692d9487eb24609d27e9e6b3a2a047e87e9da66a848cace128f434255622650b568ad5296a42c5a9c62af18985555a5098aa988ea2aad2f48aa66c6930ad3c63a0ca56cb61a17a3a8ec9525270a8484a3e32a30a5bf6328ea1a1f62ad322a52e32f313d2ab159fc4dfebb))
(br 159
(k 9 16 0x115424f3078a52f58a92984a2226e3b2b2228c8a1ab4df3cd012929e8d580d64515fb196691918b1122b0170859bf4a19661ecdf62c55ea314cf8ec8c4d99e484f51c27ac649692d7ad0c70a9e3863253c5ad0deb3915a3c62a1aac519aad908a30f66fbc4668a37ab56335516646543339be51c050f0b11d3253a3a511475e244459bf45d99ee922233dfa2ccbb74d4c7c8cf9c8f96091d7e91d7489333c5555a7498a8788a743e51da1a224cdfa74bc4e333888d7c88b3c4b59e698c5648698fb90a5acf56a749c864c8d1d7e83e9f6ad88885af5d2f138cf63d4f91ea9c90974939324cf7ecd433dfb1d0c53b57667c451e13510f114753a324bd789ac344c588a6a8ea4c9c8de4e8bd78c2dbe166f53a4d107ab3c474b0d05eabb96a3c4b51d67a742f4bb748968a576a3ae968aac476aae379c4c649e28c913226c135489c46aa7d9116288ec4dd21aa50b246894274ac44adfac11d2bb1fa3f485a2739446aa1fb134745d99e85c65422edd222669b04cd7dab474a2269b14f6222bb232e323b331ea8a9d2193417e8c54f623134791120256c84aac742f5064dc65465548e8aa9d6232b25a334a0bd6423a45ad563a504fb8ac4de6ff)
(k 9 17 0x2420f17e9ab3d18a315aa0a5a6bed8256d240eefe534bd609fb558a8a6b54e91d3558e8e952431926609fa116ad2d5d3558980ed5b15474272a6ab62a3a63b3d038d3ec518aad8ad2474a921424d55b39aac4c5f87eafcb1304969a62c68a60ab4770d3d84d8fb56c345a98a60c84789a6aac75464551d09b2b62b4979ccc23c4dbcc4e5fa6acf62a17b012442fcd3aaab4c91226495a7b15aa38687ebd496a72a59d6ff0d57c85dbe5d61a7297ac5471976a585e92d1f56abb24dd71112999976336d2445d6445298a8344c588aedf21e715445c709958f53545995e37deafd2324659a315437c8d51d7433ce02166f327adf1f3437ac549ea86759c31119e9982c34556993333d85868b33659450c935cf5be37e870d9187b37cf308aaeda66fcac1c329498c933dd642494a2246a832d5dd0c869f24a494c34f956886cd49abe47cd05fa4d529505d33389d7c88a16a597644cf91ab2942c6ac76662529c8ff96c4c85a474b0fd4e626d31e23c6164851d2d3298687aca47ac4d1d464898d394c36721a309212c53b4948569932915a62c869a252ff44e730d608f142c7dc646095f0d6a90b1761e31356c343fd770907fab4c5288ea5e8859fead67c75d20ff9ac4c3ee5291c35190f93a8a11fed13c69a5e8d13c59f1d7ecccf61f63c6162d43fd6a15aff96b06428c82f536ff8eccc21b01969fa183011830d3ee664348ebf5a723518445c6a5caca5c8c4861642c7e8756ac8e3238c80b54f11e27c8acc06467529ae113a78b3e3b336591142488873849fc7e91d386222423265a7e9ac64a3a7f86c8c498ad3253943c4c2966a9487697b454d5298482b4c5399e286a7caaa0256a1e42334e14a5139cc2dbf4f))))))
(br 67
(br 179
(br 135
(k 9 15 0x4b43e6ba9c9bf3525a0b986b04f99cca42e5e637c59b561637cb33ce6219a708bd849ab0b928b3167310929fa7359c26534b07ecd4f9444a6344ed478e122b317990b1d279868c5623312172d5c91314192bcd5b1a6599fc9a9f28891579a4c4b53159c2daa049b563335126598e188c950b78819a8499e16b334c34c5590eb615ecd314b949bce533f2121c284b14c1419c6173317987338c2e4c12dc4c39bcd562132d125a0a6a9cc4ce324a76a2a455c2454f93859af3579090ed60ce4989d62bcb5173413b4fb9cb5421329a5aa72509296ad5758bd27ac53b61311262354ed5c99a57bcd671f0af7c8d1808ad92876a033960892a72e14c62227231683131a3317e88d27c592cc3b672c1101a98b52cc27e3ead78c9440525708b598c444f566304b3898b398bf4899d65cba4ce2623f59ab31c2bf13e57a74888cd7eb8c3857e4955f0d1da9c8ed749153b622b93d8688e162adeab0d1324c555966284ad57ca412b41445da1c2b53b456d062ab922a4c5fae379c8c5a88545539608f35c8a09cce13143c4a08e19a9cdbe798a16aad46a90d8490d70b0422b4105360cd5be0c1a0c55e66aae53e4a46fae4949354a5fa74c2454cf1338e616b1521ac16fb857e45466be476a1ac10e1a98e134430b0653253a438ccd9a8949f2cd84bf445430b066a2b5f2d519a285aa4548ab35c6252ed354569c3155cbcd5f33)
(br 153
(k 9 17 0x1e7293e424aaf7cc346f8e93ccfd5787ed04d59f8d31d2af0d59a8b994a8c0ce69ae5aaf35285a9725699d9f191014e49f9be45ab66a2b53994929505e63e43f4e9448fd3a52a3a572172891447b1a27356cd42b572f3578a30ad7c8ad9a9e6af6682d5f294b2ce919a5a9415cbce13150789eaa31153ac57d1a6a9c2c18c992af9a941326121aa1824d5ab19468f319a6fb54a2a1a4d5416a98592af28e02304f10d54247ac355ec90cb28cdf868ad4e4f38aad5f21f228b153e4e63e4505731579abc808d54051522b41a2a12a37dc7c13960b25a62725ca8456ad41ed415693968bec3e672d31fa7a8d36a8f91f2fb56b255f13182568ad5a8a38c84655a7c982a3378b892580a8c8c91951b7e960b94fb7c7c9098aa8df622aad22ad53a4748ad29bac5692580b7d7f0b1827e8bf27cf62b44d97e405293c55b253a49884eafdeafd3391522ad31729f798f138c2b4a580ae50d658bd42d014345e96acd2168aa024961ae10897898a4e4f35abd48090d405d2405e60d35ec0672b9519253d47aae4798e380879ca4e37ec647e946948f31965fbd5c64e4709eaacbcd73151ea4059a5187b28ccb928f5142cd7ec355f23)
(br 145
(k 9 14 0xf3172bf0fd0e92b57270c04a60e1628469da532b5731579aac2d5153c6161daa0a9ecd10d96a2ae10c580a1a788c133dfb3120278a727ea2af5b786690d5ca7c2f572504bd668c52f515708c52e5eb013f8a12744e956e113af511f808f58a856c5616b99fa8c888cb8082ba3ead9f8cd226f59c87ac04a1a4b0d1da2347b4957a0fb32d5525568c132d2a4345c9a2735ac465a068a7a6378b2ccd079aad52669e33f7e8ab15af1146608f5568b5235e6b9172868a332cad3cdeb4b14643596798b94359b638aabc406220f530a8e1a19c7aa8de2272533cc79a7252cc464a1af50ab9cc4dfa3f47e862972a39c8b979bd62ad30535f96a344b59c85a8b56897e6714c50a8e5a24b0b12d68a4b0107396c453a0ad9c8b5888ad8abe48a862a8e4a314c118aa368c05564550116a5ec44e90c93385357ab4455395a8ad1a3015ea8de22f415b2551a872d16a7494392c561aeb)
(k 9 16 0x1c6cb7c90160abc67b4ceb96c4424ce33cd5e304f31825ebf496b55a622296ad4cd355d71917e17eeb928df948f5122d1404344b5b7ab4346e216651bc55a80bac689415c529568ad80b7e5a2cc6097a479722b5016aa8c28c51a0e333105ab7d064996617a6898b1111988a443556a356321fe5cbee22ad0c588c05472d11922afb51ca67f0b060ce478a2aad299157983c6ca8ac943ed5a1567dcd672445932d5789ccb4325ea7ca164b464c96233f75864a4c470d6fb6f878ca54f12d48cfc549e2968889fa7b9fb2415eff3d94147929a78af5bc969fa6723e773969c4c788d507cab5fe7ad365a8489893af1252a6cb4948b92c268a62b53069a2d62309aa82f4f93fe9b2d12596a13418087ccc47cbd42e5f6182d53e56aff9c86ac2c85c041723cdaacd7dc5480c267e26a3c6231328c2e5f6f30f11f288c555a1dacb599154b4ad096bfd09a6a525150988d54a0c047fce5474b578609568f19c5795713156789823e5aa4267a32464ad478af45ab5622b30abad8406162629cad5f34d1aa9ca034110d355825e82cd0656d5486ce56b11a5a8dd615a8308abcd532da963cc737dabc809019684065a8ad4d0630460c55e6ab17a445096293f4545c98b094893f0eb858cd7ccb47cc555a9c8c52223ee6ab9808335f71579a8dbf1f))))
(br 135
(k 9 15 0x29b310f396d04598ed3349d2e4d579ce43e67a1bef92831b9685794c92acc494f959b3492b85139c9134945a9671912559c2c425413c556598fe16aeb294a0a2278acd273d1aa6f8b38d8f9899594646fdbc6fcb5c31f9ad4c4946fcb6821faa5272c11667b1728694adf9a89338c69a2649cb479a233d18a34ce344d827cce45c9a671cc42e5139c8f942cb925a7ec46620a976d045ac467ab38dd3c8d8b3888cd798b33cc1dacd59c6e72282889fd0b9285ce36479cc3d91e13a85c95be8305ec251e0ff098dace6a11b3facc355155c8a0b14d555966f398d2c24af3579531667b09ec44ed59c6c2ce366abccfe1fa88bc44051192d4c456a6d51aa928b62e5a626a6ac646499b2557a3c495316abcc92a222e5da80866859ad5e3350c92d567119ec6d260569aa7696d1e3e4ed8dc4c76a9af32bc17a66c6c75b55e2798acc6cd5768eb88ace3e11e8da4c424ed4794f424ed8dace173f22a76a1a454ed435822bc99304608e1aed4c335e33f928ed4953d4c6222ac4355ecd10dadcc5fa3c5153b41830171931868cd07d3855ac978c94569154957a76c445f97a3b572e90af668bf98bf4f653c53ca671a7c3f4cdaa935868cd304a12b64a9e8a0d3dc6af13d6694f98ace3613d579671b0c570aac7ea2a282fda7b8c384ed11a76d062ab979892aaa9e91f29bac4950d56b84ad90d29ae44357221a536688317286d6e629f10d9aa822e67a2e50d98afdbf23)
(br 143
(k 9 14 0xa0d847899228d6b5519278d64425464255f5f0f115a79ad54616ac11827cd7d5e5b1bc4246495ab57c8b59a86a9da6295af9a0aac849427896a649091f341af89f05aab4e6af1427896aa32d83facc7ca8cde43501424849012b682f955d4c34672518ab23c44501426822034d4e65aa3ad8142c931abc78888ab56aa3088b255e5b12d5a901273114259217aa378a0c101434a6ad1e2d15789d17af151c8c868d180828da3019a95518264c24b5272d17caae86eb0434b9344ad284e74505ac468aa3919391e74d4d43e62a80a134155880aac156c99ea83090912b67a9a8cd182831f2ad15701a0c5486a1220e22569922ae034526a7c95914a70dc54114170be55a3e5921f2a31f2ab80cb6a616a649e225a2b68b0d91abc4b4f14192d45646a316a608c13ad231c275be61a09d788a396cd49c8a53d65b4180a12aba1b7c3cc808609416294df2eb0d5304b980a12df558c93c480a1688bad6619278957430c12b4a63d8c91a25694dbf232cc505233ee0288bcd5e3cc2f60284aac4d4f9809014e456ad6172d20288a171909ca75157ca222f4cd172f580c8c9888aa22ad3cc6ac05724059a84bed473f)
(br 145
(k 9 13 0x2d622a31da21a776f90c699253b6361da92c6c8db2c689f6929ed5e09f3265b0d454578b94f91555cf42bd2207b57c3457bf5924444d34464bf53f451f2142af2adfb396f9ac57b8c808f1889fa3cc92c046087956c34868b54365a78c455e404f321afd69864c3457d14868bf27486a32afa2bf46090d4f90b4355a15f0d64c84274b91a262bce222b49f13f6f17e1ad5ec986cb5be3b456c2c579662e4cd1e53e2f4795687f1676f166e364c34798c97a8a3668f127acd57bf42e4fe24a7f5582a58a5e9fd460fb2d14b3d1fa1f59b4157c06374f08abcceb34c324435fb7c1f2ad8a8d180829d54929a3432ce221fa8894c3f4ed88a0343202b3b7abcae1e6d337c232fd4899224b1b80abcd60fd489e7130bf48874ad4c1315e715122648b3315e7111462049d3c532336822751b2acf192c04fe173113a4eb37cb3202569be1ed1b59abc6696a2b5da2f5022b5013d53a384bd15aed5ca8e173f)
(k 9 14 0x7dc945195e5557e7d8df2bde3214b45f8a37d9e22727da8c28e62df1ea08f41a8da25f8fb56d0c37ca37d87da8e622fc41b44173555a9f6ada1c465a0ed51a74b91068094356b546a8d51aadfaaafc2b501519012b68650dbf2d0b956bec6a9be0e15fd0cb356bc64208f59abcdf18266888cb48499b355e8f52d4ed2f5021da6f284fb5c9011115a942ad20c5c99afb6aa8e333f0b7a7335698306423265b4f6f88f1ab2127278cb47c87caacc93c6cb251922e4d5216f15687ece47cab456d0476a2af355a2c16b2d4d6164882b92735119968d590c2d5a64b7c478d50e95c9aa7b2728f9a87b23e22d39fc4c13f317e8c984a1a808c9067ab4f5a1cb4628df6496b3122b39077224d671d05f20c92b56b4321a8cce4424ed698df648c95acc622425131128c95b1519f4b056a4d561be917888aa2686ab56a22c49abcdf64d0e6a3246496cab262d30913cdda3cdfa334c580d0498a722acd38092d2722ce62d3a6876c4c495924c5a6fd18a66c0682f912d17a6ace5e23a5392b43165af35a89f2ccaf64c44988a32cc518b559c64868b37abc6730ba78304cf5690b50a8c809dab31f242511505e621649abc90a32454a9889257ca8c88acd5ab51f214c23a4d5e216ad40566f10935787ea133544566c907698b417985ec94c50df4a98b3d64860bb4ad3cc84b25fa24b4180844d5ac90c9848fd32501226ada0b15f2ab22280a9e3e56a3e4fd406823ccf576b4e7f1b)))))
(br 59
(br 135
(k 9 17 0xb9334e11c2669734f13a69a6c1aaa17991f4e4bb69abca093d8e86297a5db845db343150d55ae4424e14757e1431d5d90d256e126b09559cc4a90d4756a14481264d338e4a24aa14351f9aabe9a890ed94884c2c7ec765a53d130fda4cb4b182be3f1d15ee1a99c689c96823cc1a2ab84ca4498c5156e9a9855b45e71d9e8fd1e31d2922864a3167b090a178a0255492a86134d06ac95e2285fa127250e324d1e62cf61237c659cc71abcbb80dde6aa52524a5e60952d495a435547cc59ec448fa5b4113d494a5c353657ca42bd1b2b89b1e69f1a7773f88571cd6123144258b2d1e6ed4941c71b9ac35c23f492bb4769532c4d586ca626c115a156949e7494f54a21ab104acf5626296a7d19655a943f4f332c9362865aad7e18a9921acb5a9ce120c54356a931e609328ab4e69f15a79aed9a4741cd5a5db3412d4f23e959ce6ac526b0d7089e90d9a8b59590d11a4c96a52d24568cd4a94a6acf6a6730bb8d9aad30d59ebcd5e50447da286ce43555e5f8ad254a55dcf626f9094aed0b928aa90b92d0424de219a8f3169224e1b3513e44d5649cf6361aa1a33d4e63a0ad64aae831323a4f53988a6ad38f93d0f1929ab1124b290b55d955315273595bac1ccf10f1335271bb18949ab2b05aa7c5a9d65caace62e5771b69884cac5f85a9cd3e295771b718868bf6aca45d8d555c762618a7e99b2938c668629cd562554f242d15dc6c1cd3e55b55e731)
(br 105
(k 9 16 0x18232460ab45e9622458256ce6530d141429e27e90d4c6731d0cf7887e97b350e63ad0b1d142798f97e8952e4c528583298484d9f33124a5abac2167a2f4b52e44f956c5a5c26232b0af137310bd9abac4c95a6a94d505e6f51d62b4d196a671d808ed1aaf52671d16a99bae1a314f529a354c5758ad3d5434121a272eb88ad417aeb889ea78b444351d568c511d5cbd5e643583337f8c9474e91255e873136855a93162c44928c52f652314b52530d7f8a176b06131f1fe28cbb5c875494a113250984f111a50aed5e0bb39bd4b910d40492aee8a7a8f384abc7a8b9314a179a02ff4484f9cc5d9225c8e6184733c5fea198827d0a1e6ab26a76a7ce709131888989cdfa264bd35602ff6082d5430921a84ae44055a4756aff679412824050923b2521341c09cc9e94292880c7486a13354a49ac46aa143094068285099569721d57af17582fd2280bfc4ad6aaf17e3fceb6096223aff3ad6a23ab5579841d684a8479a3ac55595e1fe6a8c54ca7d6a7316a518849ea8eb14eb55a143557ef11422555e2d476a6680a85eabb7cc6c1aa5e8ab26d6a6117a55bc42c4a17eaee623d4bd21ad517a5a8b52b4ab7ac7511758769624e5ab290852ee7a9cc4442a725dd05821e29cabc4e58264aac4a929508f555aedf313)
(br 120
(k 9 14 0x4cd110cd2f4a1294ad5d95e1774d1d5be1f2af3ae232b1d6578732bccf19a3355ef91394ce3a37d339abae1a3ac4c4eb5ea8c294e64bdd6bb14a75a3aaf80855bac0ab8e9aaeba1abc5ea8dff1f08ea5aa53acf95783a54a7324d7627caf15e96aec33642334f5948bb2f65aa3a58758cd435f2a3378a5384eb11f5a8a53ad7aa30df508f93ad5a96aed070b04ecc5be1e49d2fdd63ad5e19a7a8eb3e55a529e47594b2d0955f85355abd77130ff33d261cd3e434ff0cd7cab5464d480d054d3e55e0bd808932f4a556a8c334668ead15c8a53456a9f16a9a90b19b01529d6335f21fe80a943363e21a9aad5c6f9afabc334b544a6242d4a334ad2d5f2bb2389f068bfd01528cd7cabc7c94abb0cd24b013fd4a40662335f2a3a5889aec15aff7c9d6a33787324c579ec4e9321cd3f3110d5c9c27fb3c899fe2d5c257be41cd3eeb5f8ff4343a9fe344b58e8fd3d4b55dcc415abb7e8ad7fa947fb3c2d4d18ebac4c91d2b45295abb92870ab56a474fd68be5571b)
(br 100
(k 8 12 0x88a160a179d2c285827c9ce132b084a94c1a19e71f27266c4c6090d2571142c52983139684954150c4dfabb07095f111365f95f09958a59e6af8f83152584a9457be61621a7eafc7e8a186aee26df027cbb41c7e021ab2b1071f889292731d286a08af9c89d2be97250bb8f85a97683a1cb616156f914155bd6262fc42857c2e972512a5ec4424a9b5eb045eb7e12eb15e84a1a2ee2622c50aecde1feaf20215b297ac2c4f860a6d16284f50c194c955f09176182ff57c36964247a8c186c4c3f48eab5163f4c157bfd7f33)
(br 95
(k 8 13 0x5795b29868e915a73116858eccc6f92d37c71abceb88871abc5ca521cd3aeb37e132b202a5884b04cf13345bfc2aca6eb4287ca4c385827ca7c25670ccd3eeb0938e956304853f4b54f8f94955acf398708e162c044454d4cc67ad572579c30d19e57bf4474b1989f2f55dc6c2b6662d4ad3d5d618275ab4c230494a22a0bad0a1fa20c9184cc4c104cd05ea4761aeb6f8eb252c125288cb44c4ea55bf4f50ad3d6362b6427ebe57713)
(k 9 15 0x28c759be1aa86bacdf2121ff4b8d9cd3e4344cbfc8fc2546c11d6459be236730e6eb37d3e4e4859ff1d404435aaeb30546b90eb294f9a5884a1a809e74b0f3848f337cad80a959a3cc89ce4df1337f880c7d2b84a275f2121ab2986d2d82af08dc050b8e88f8b9384cd3d6370142c70c348ea1686bac75c4cde47c569bf0b44d06bb08ea8ceb848eb0ad7a8f9294c1908a53d5fabb89876be4314e6fd0b92f4c53985ca94eb42c744854a609fa3fce17c9d6ad062a2e623b484b14fd35582315f2f30ed7c8c13e5311258ea2698a95fabb8d91d444bb125868c123aeb23aa384c7c7e9fe3fd5a3463a2947fb047f996f933cf3a585794afd0f55092a528e156be5771b09ca2d822b51d1eb39758a55dc4e5aab14a609d62ec90aadf2177131771b88866c6c8dc849cc451d7f841c851b56c7691b92a3aa510633532495c2f90bd3863a5151b92bae160ed608c542a7c429971d0afc6d3e8eb361215af905698af93b64213a6abacf93d64b0b17215b1b7f82b53d8fa56d5495d7111d6908a32ee5e1fec1183390c19cbae3e2bc3055e4cab43fd8275a7c75aee662e4cd15ead2627caee370d0d18d866a8c85a0eaa2ac9b1cceb26a88abe5709a5888a26ad1337f8d585a271d4ac858f94455a446574b21a7f851bae1689ce41fe9f8d87cc350b1827cbfd4621ac119668be55e4ac6ac7488d2c88a1a2e61689ce5d66109f474559972b8491f13f2f868a5c6c8e8ab5690620cab4fc7dfe52c28dd683859cc32e1226b0d758ad67898a647aa1acb0932664270ab4d17cb343e61a22286bac68be616df11114656be61a21aeb3e475a8c334e17c99ead85aee5ab5))))))
(br 135
(k 9 16 0xb1296c629484a4e768f13b24cf3588425315eac45eae5a638c2958215d7a5cb4d1e9b27a18d5a92a1276913424629aaeb4ca16719093b5261aaeb46c9882559a62d0466c24ed9ecec7586acf4ad89c7c315d70b3788dcf4e319a52cec3f4c116ad51e3293ce7b131a63c5921e2435a869ca474ae4f137a6cfeb313bad9c6495312b4495c2a9212898f175a748987ea4a7d3a6a632ce9306769b2bafc15a930f62c47b4d8ed2d526590f6224a539929226f138d367d03c4fab12653649ba42d5d280a92265093b490a3ab59ea4ab31f8648c94ca1276a3c2d5d68aba4b31135988aa35364945cc545c95ad53d8e1424e71faf913226a9c943452216ab9498bf0e6791725067ab54a88aad45cbb51b5511a31889234f629452a54e64a4e34d9f46885e972933c81c71b66c249ebb51a495921f3392a5a68f17e4a8a634d1e2f48d4d8a539875af4b549ba465863478cb1093b51ab92b4893d856a343a4cb52a24529538a9f2953985eb4c78962b5060d4e4ac92123acc15a9da54c79ad4ed8aa35371f2babc534eb16675cd64a19b2d4d69215f4d3ae7a344e39887b26a92a7a848ad8eacc254ad5a98a5c899599cc3cd72789c69b11b3c4d559bae3e34c5aa22931313ae723ad319a9d48596a629a671a642d4edb1a6224dd74d0b52e4c54991571b86560b549cac69936334fd314d54486ab4d7f3105298a6acb51d14b21a0860966fd09d59972c53361210a66c2475966f15acf6769f)
(br 105
(k 9 14 0x24e632d056cf58a98c841f48f13ec55543cccf459f33d0a52d4fd35517318eccc3c67a988799cc85848f93acc518a5e9fb3188cbc15aeb33de21d260ae45e97e4f8f9579cc2e4b54d93e85848354b598a6c7cabcb917a6a96aeb1625796a2d5730988cac998f52e4ad345e21a2eb888d51d74112da698275b444dc948e95e1134d4c4c17f89cabc56a7dd733809251465c89f5995e3fd832d18a7ad042d4f54f89f23aaf282b3a9a56731662cc811115056a733fd3e8584c7c929ea9d9fe1cc85849091017aa13250bb4f5fa84a033b598f51670914a4f5673b0f5345fa808599ce12af068a949aa26929e8c52b4a5224689ea758fbfe9a1257ea033b09f2aab339c245c8995696aff6790914a4792614d3e14afd0e70959cee6240459c24598bf2cd3e8511d355fe2f602f175825b317aaecb50ff7a895579312ed6ad11ea6a8995aafc5a8688d29f098a3532f51faa55d8ff54b142bd09928733ae627a84cbd602b37cc6c176c1968d5788c53b612176c11414c576a5141355254c6764ee3a2ee5e26672b37e85c96a5787ed0576a525e1333bb4acc4ca3a2cc9cabe52eb7a87e98aa50bb4c89954afc3f4849fa97cf52a3f48f528bb4e532b3166688994492a47abdf313)
(br 95
(k 9 15 0x3c4d126a8e894a3aaf7e8eb0b571abdf31513638d5e3c5d7110b9275d638d5f090bb96a4225a7ea3a27a70a7c998aaee5e0749aa9b249313a8fd3547599e44ba5171d2aa1d536264e11d53e4f54915b43183314b47e95b5545c5666ff1d61adfe33ceb27c3fd1615af93fd3f432982d47fbf59ea92bc1445c9317f9ea7518ae18a84055b33759f22b4fd67a7ce626497a2c849093f662424f53862a4245a98a56b85f29f1122048d2662a7cabdc62621d670d044c95b258abe47a89957bf427495928eb2bd3301070b153e38d324f52aaac25671b07f8d88326dd61e2455aa30515aa9669b0d53e87d4687548932132ad3b5127b5787ad04469627d1f2c515a548a996c7438d0a3e552c915a304e34287f972b113258ab62a25e7e9ec8d9c6f954d55163d4f93f4568ad7a8989f5fa8d1f27a931444ea3d6529518a1f62a454c53b5f21e27f9c67d7e9413e4ff1661ecfb297aa657713)
(br 120
(k 9 15 0x15a5ca7c598952b57644d1f57c941671f33cbb479013e5114f8a317647d668f328bb22a88a8caf469f45d8bd0ca899137aaed2a2ed5a0f95d9951f1ea4497132c4d669907c8d6bb6697a2ecaf7e91f808568ad759727aaec3e63eaf8aa26d113e59a262bcb38aa22b5088a031b1d70b4f89f0e611b9ab4526af0ad888bd2d5d2bb7f8a3066a64bda091a7c91558aec166eb80a229f068a4e36899131a24d4ea92c5489be63eafaf91c709d61964f97612acd59c6dfa2e4bb176518b92f66b1f172519771b04fc6ca35c97a2f4ad5d9d667c7602136eb0b516a56b2d260935c96a534fc6c4c97224d1e22b3305399bd55abb22a8f91526e660bd4a9725694c5ab2e36a37f8ad13649ad47495abb19a588d15a8f956a8c7aace16334c93ac548b34c88abd44cacd5abb899bc3fe3e264bd334d18599e0ff5e8bd2aab567c7d460eb7cc5511202889d71f0f94ace625a94d0d1f75c2c3e5538fbfc162952b4a5948ad708ff2c4668fa6f4cc4d7683)
(k 9 15 0xb32bc0ad90abd26ff23e3ac3862ab38da7c1f27ac7e7224d5a23f111fe3d4d12b5f31519b092391b237114253f5f10b23eff518890e928dfeb92b57642d131f31b5984cc799831f8abfc3ce5e2e6662cccd8fc241823d5d71fa29ff0b172688f95693d2b5671b4f9bc898454eb8faedfe83166578937f895a3eaf3ad111d70b3fd3e1fea312a56abc8888a99ab9346129f236899eab30bd12b3ce2a814a92b3d4d12b48fa8d1a4582e62b09498f52b4d1445094f91ebe1371f4ac5193e1fc9359c6c5c967130952cd024e91d5c8a366c244a98a2544cacccb7a87cb34f53855a07d51b3da24dc2c22ac509f8aa545d9464fae6c2424a0c567a27c4a97265a8dea18270a349322c9f568eb4dbfcde14385a8c7faec8fa16222953d48fab5fecf41cb42ecaf7f91f1322cceb70c6d3e2b513226f524a2be3f0113e57c4457c26be04dcce3aff17626cb375c7c758535d8609aa3849992bad670b19a548c53d4fd5dc4c33d5a2b4678f57caa5962127aa14265eabb1017088f7aaa4568ad49844944e14f8a0c0424e7b094ab35671b378445098f8e12661667bac9ea628f9111d7253d6163d4fd89aed06c9)))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 109 (by decide) [119] [131] (by decide) OMA.W315FirstRed.r_bits109 OMA.W315FirstRed.b_bits109
      OMA.W315FirstRed.closed109 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
