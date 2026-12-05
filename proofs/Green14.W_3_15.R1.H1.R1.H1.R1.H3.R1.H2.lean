import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H1_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H1.R1.H1.R1.H3.R1.H2`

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
    (hk : reject3 218 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR122 : Nat := 0x2000000000000000000000004001000000000000000000000000000
def rootB122 : Nat := 0x3ffe000000000000000000000000000

lemma r_bits122 : ∀ x : Fin 218, Bit rootR122 x.val → x.val = 108 ∨ x.val = 122 ∨ x.val = 217 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits122 : ∀ x : Fin 218, Bit rootB122 x.val → 108 < x.val ∧ x.val < 122 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed122 : ClosedState 218 (rootR122, rootB122) :=
(br 103
(br 129
(br 101
(br 130
(br 78
(k 9 16 0x45c4fa9c53a6a4d5febf14e4bd16b711a187393a91749d0626b1710dab94f2349d3e252b52ddaf6117e5b846adcbf4590f27cd75392b253434e449daf615aa044f9ae0a5a1ae4b31434acb26badd161029f2dc93accd75390f1433d91a830d24094a58451ce51a59d2b23b435b9649c87ba1b5d6a26751257191667d9af3561c849494f50ea216465a488f1167727c9ea92b70832d4c3478b5869493e9356bd5c1dcb7292d75a9513e8733fd17433893d4a4a788ba1c848694f978fb22e875121a6b8633e8711f4631965e22e8749428458fa831f68ba7c3ee529ea6ad7b088c8ffa19068b097c7692949f5aa0632de930f2ba48cb7a4c752b05b9dd6a50d06d792ac44e43392e6bc851618d395a88f35c4f9aea730c53986639a9212c3390ce2ad3e6ba9e4e54539858aaccc6b8c3aacd45a85f35c6345d0c27d0222ca728ce632c1)
(k 9 14 0x2ac4693eb924e49d296b92721b2f64ad43ed0911a8b5c927286a6cad29117395a87d29c46ae4939271b497c344b9f59249daeb5b0a042ace211ab752d4422d2a3ecc3186205169f468ab16ea1c744b92750d2b0d256a19438e8792868b3de1a8d5a8ff47422e3ab725e2e4612d68616b438ea354b2116133a125d5614b88d28ca7087a04e21f56e46a5d6a14f2b43cbb4a85ac2c85850dfe8b8eadc5463a9e8831517fc769a1073d42a354ad105ba15f2294858488b11e45a947b91611743908b750df2858e88b11e2047145ad44f87da7ca73c9ee2dd16851865386aa867f7b843d0d1695869251134ae8a9ec24959253f96e4bd2b85d2438a165b93d93ca43891d979432670d9490d4f49ea874d354688c94aa164e25e9396e6b9538ea3cd52064b513e951524458d7519c44751e6ba1a9786ba047722c52b46868526a22d065d92349daf6110f35d021356bc5d1d24f194793346493d461a1f73530d574d46ac4a192b8c9171af351a25ac9e7a135479394d5fea70c67fa9423d0a52aacda50c139544b26898c7f9b51ea514a16b43559727fa163a14d8c85192f439ca04538714b8fb30ca74fa149aa7aa89354f5515f8812c49f16a87a1a561ac1))
(br 100
(k 9 16 0x1151664ac2c92a6a0b156a548d8c8b329df7172321f685a471946925424fa2c5fa2c47e8fa9f2322fcb5469faa3119369273e9351171946a9ea68114a4c83e9fa39a454e4b842a948596e9914a3e8fd32a456614a5914b1d16e7d25e16e589cc51b5e2e8d0a51468d2c62efd45927464ad0a69f56a3ed51569c43ea448b8fb496c61f45dbeca7a88b37b8176327345ac52a14e95162b516e589f445cb55187d3ecd753a3429d62fd40ca40f74ac666299a4e49e4620439a4e959493917e7bcd49a93546527919f34d369334944a895a98bf4f9633109558cd4254d249c5f4f963232729a9233c94aaac2c4c62ef90972169538963295689a9294d4d659c5c2462efb7e8971467ba24990c6a51822cc6d378c14ca141dc6d609eeb58eaac2348b256520f245a545bcbe4614e8d2549785b917530faa196f2f2365285ad50227cb312e5190b3cab4458a1916714cad42d516116b57ba3449e463de1621e7922cf738a566223451bdc4fc243e92f3dd2a28f2343a2d6221d1d42c4384fa86714bab44b9f41c46398a329aa169560c348685abde324665625493a9c85a648b0ab28c5f9628ba1c5e5219c53d4451a2c5b956f71435194ec19c91713229ea210f196084caadee77146378fa304f75a92742d324652753a544ae1e2548692a8d8c90fa1a2e62ff)
(br 140
(k 9 15 0x52c98a16f71eeab2624ae9645d274adeeff10d6088b97ea72ae5fb0d3a2121ae6d608c34e8c37b98d4a1215ca2c2058643d7e9d186529173ed5af746cd45696aa88bf2453a2d4ad7b9514a8489af4b2fc55c914ebdd1612afd1fa7b944a58ad7b92a610fda59ee915287ea944194b3ddaeb505f975a1a96b0a0c7ba96d75aa75032904ce2e59528a79518b9651a45cffa58ab16a8f14e9115a5293a36a5c4e86da8a36261164c4d29d0a74ea449995753e62809228d5f81d46d4b922ad09145a745c95a4056a8d13135d162456606f2ac5145eaf311ff392c8c19a847d4c3051eff36a95ef1d05fa7d162fc86c852e29751061a2e9689c052152890a1c30a5430a8c8b9f684a5d5a16e5fa2c2cd0290b0d3ad50d73c90228ea5176355463cab50e29440ad51e2527fbf429c45399722ad66ad4888b9fe60855ab5ee910c25aaec8b94e25351a3a1e7306114ebf2ac6f5685dca5fa674a87913135e2e45df66194f511f65a946f74692328f291257b89e87cd491892b5e528ead43d8ce4391ec34e94707143c8c9a9026a8fb1fa831ab0f399871713a6a852a6b1751ce6235871d26a51c7ea3b4f98a56474832fd0fa1bfd16b1)
(br 125
(k 8 13 0xb198c5c5587d5895af91473dc9613c4ea5c5895af72e8b540ca402ed462747948b12b45c96256d465e919fc2a3318b8569635145440c85f24344e8ad2eea31341c5455b2f04e95a6725ea3171066b95a2a31348bde52272909fc6791a342c646274792a2952c4488952fcb199c1c256a22352235d0230d631794bf40b12c28d08d5699ea313a38a1ab489d1dee2429f2444e561545aaad978d5878409ab51045ac696354b1a3da4a88b08f7a8b54b1a3a1e79129a594b53e4252c329234fa8a362f35)
(br 135
(k 9 14 0x5b9fa85cc49083c91b171fa93c8e62b11662cd86235161e48d53cd4536621633d1fb31919430b1a6cc61650e6a4d5317c849e7ab30fd29b27b3cc42d490b463a162d18588ec9c3caa24e9ce2f43beaac42cb75989d2356211a8b12e59b0e6a2929722c30c8b3457f55097308c15a858a349d1064ba95a22c5174308b1a29d588915596ab38eae493830d4d7ecc40fe7d93d256230e6a0a72d50a22cb54e9434c8c346c8425d3a50d3246c4c26642a89822349968afc4c90a458a8a74ca16e9d22d6a2748b46ac63b0d2620fd2352b3127222c85a566299a6851e2739151a5a8f3117e0ee992d423562d155917438e8a1a43394aca888d1e445ad687317c841afc8b08ba1c5c338d745b0ca38d7a5a9e6aff05d2fc30c59a666a79808b3d2d470651e5673d1322347161d542748b9e53217d1743908b314a58a1a59a2c2fcb18ea4a7d09a9e5662cd721fab352b0ea2d5)
(k 9 16 0x4e9ef1d0977c84ba963a14b1d404d78b88bca458a2e6bc75ff430589fe8b1629d3de3a3fca1c5d063fc4853a7bc744cca4f9569171631d11640ca5aeb71072de5e3e4468de5bca445e8698bfc8bcd55a45c46cbc56a268bcd6024bd3150c1ef29469fa6f1564e97222daa116b946cd409d559ce869887397adc9aa62344b522e86ff8e84a626ff1324e8f91f3214a50230c56a64a79a8992522663a9d1228ea2d6f2f0b51069d9488488d68ca4488912349968c756e29c3a86a9e4c113e9d2fa666a2d49909d94a3ad17fc9eaabf08730cd73889d1730913294a3a122ad2e5aa719386a8d53ad3c3565f678585ca04a5355fa424d1129b3a1d6e1727512ab1162d513e1aa9f245621770d1f422d76d54c84892f633055a2527d0c668cc53a510a32ecb74c8912ed624753a6514f26aff568fd2622c67b2714f35b18b913256b56027913a2e49d3a89d4095742c3e95a4ec9cb74c893a642664248ab490a75ab555f8fd16e30dfb1722e0d133d5e164e5317e89d5bbfc9e9314f4aac869e23a58a9c4f6c226279a6a7299346cf27558d7087869ae9910e97a946b9ff1d03ba75aeb12120b29d426522763a4743f94ed758c9c4e5fe938a52c65f0b5a853ad4bb14e5564298d3c3592a5f9621aca52c5861acbf254b1688810a56196f211fb3114f859317e96eb1ba99c186d5908d186a5225cff21b57162d7859010d14c963310996ac8529938d14a45296268cc5fa264a730d179a9e45891d2dd4e23a59162d75a88124298a7d860a394a3b551fb310eb0d68a7421e1a24298a1b5745e6a53c4cc9194a73675550d21a1a3074e9ff317ea2d1b23))))))
(br 125
(br 126
(k 7 14 0x545392ce29d9a5f9399790d294b11933983c8c2a2c99286697264830ce22ad22a72b4978ce47ae51a13e48ae5aa12239a0d63519a8a18cd33b24d58cc5c186a72fcb34e86bcc4915288d296832ec1e4ab4a897a9d1a6aa457225eb314a46a5ea76488f8f22948d4ad2c3491abf11a64cbd5a5448b116a708b5391741ca7b1a4486a461e49d0de9ad44e6ad1724a94745aec5688b53b256329)
(br 106
(k 8 14 0x10d22e7caa32517e5c9761dc8725c559774712e9356ca445cb19281e55a912c456a1aa19482c4a128ead86ca497a2f25a89fc9498e1223cab5ee0ad48ca5518b887976b10668ab89b1d221447958ab48f92f47d2e5462eb931848aac9d21e5dac48699ab9129b8844df279b08671ee7b4bea2ad388ad0bf30d3a8695b2924a86d4447d2e5462e30dee47ca1c5d8e631137b856ca62e7f50cd43dd172268ba455654441863cd62691569514d422d3e812524266a915c95117263ce44597e61847d1333aad8f2950a3447e0a2e4a8892a1a8750acca8ab65e2cc24ce247c63c4d22ad05f30e3e25f3911f47898832b61aa194b4c2e4b312eb12ec2c53b4b90ead9f810e95a8ab489a844eaa2b1a38bf33646142438a111ab94bcfc58858982835090d335734782832d0c9d8ab28a8389a0a6699c4d5764d68e32a3e2f19)
(br 131
(k 8 15 0x9098eb13245c8bb5a89356845aed632922e2b6522fca12b642f916398a4213b217c88b0835a8f756972930af92d62bb94890a4b593245093a56886a543892a7d192ad2756329094a556622f3112b214a5624852956be6a27f0b92c5065d8326a3314862e274f722c56972930d14a96243aec5885099d860ceb91395c95a7f4981c4952e50e49d9c418e24a9246ba85775f12607b86ae54235c8322cbb5886190a4f31c5c986675389556d465229c485295fa2c4795a5aa4c94aedf28d15a64845ddc235725f15f49b0e561cc8730e8e0cec34e491324ad97894a5f2512b4ec85f2d3)
(k 9 14 0x30cce8c85abe5a73f20a3294269b1c5a94a16a7f588c3102b52c60a7cb5c4acd75893f4be0af728627c48ac66a3e49aac576284458febf2ec5288b40ad44d4aa4eac5af171f20a127d16bf0feb52ecb18b85d07f509b4cd0bf6ba766a47cf73e5a627c12264a2d7f430675396224c48a2d7e59cd45a90f5f864ca453a7566d397a643de6a9787baa3311631907331e32c908caa28f58831d06f7a19512cc7397cd62e19cd31a41c4a1649ec9092a44d21338a3c4da6435137ba34339a6348f73d83de329522e23c7b7bcd5632510d58879275518988aa1a8735e7e20c4851ab51ce2e2c4c71223d8d26489546a4def431922d4c93f91a598649b5a72f9492f08f2a8ce97a3418e91898679084ecfe4a2765f3508aa4a94c5c8bc4d1e24d3a22a94c5d5622a1764283494325562746723d071363d0df2ad115a69156487d2b48b98f2513a1ae39a4d5b217c93913b2522e7b9af218289284fb2422cab1ae83a193b47ac69b171024a863a7c50ce753156638a529d034d3694d4e42c6869ca561a07b6bcfca39ae10252ddd3e58d0c619473dce53b058c92b27f250f751d3a51d4f391722a2909b54f2f24a102398811cd3aa797be5a6c1))))
(br 105
(br 131
(k 8 13 0x30d272b24a2844eace428b1663254e6a8c39584e972a514259b5516166d55dc8c28572226b75692f1326ac9d66458569ac5094e24d6a5f0b94986aab4a15b9252d43ba64275328b142d55992c86926478931aa33a2d4253b0e5614a51d5b090ad598da4aa64254ad4c94a50ad42948992a8d50b0d77290da31c3dace9e28497a26b316a6a8ad2858e6b928a70b3a4c945c91e2e50d31d4ec395886ad4b9172c30b32fd3a2cca16a83c94ab329ea15cd2d1630d0d15ad514252ae5771d0bb5a93a29ab527a3ea3a9916a5ad162274b3da75662532b5391d1264789ea97135b8d51f49d599ec476968b16e5a9862dcb5126c3949252dcc36acac44e8e2dcae28f1347aed42f9)
(br 95
(k 8 13 0xa7036a6616ad0994195ab523e3e8b7868b77f91d2171f09f5da17274783fc9d4ccd5053e48f8995d86f9dc76aec113a2e529568bb474ad08baba753249c7bcd52909f5dc144edee4d64f1d1762ee4ef9479294149dc74f95bc9412e5b94ead29e85a763a2e4ad30ca74690b27425662ff27e8fca532fd16622d6e1026b538b34c88b12936902a7266aa42d3e116c109d7cadc4ea661e2dc1b54e5bd2e3a2971d05b1ad1e9956cbc4ec9fa463de768b15a4caeeae0bb4cc9d3d15a50cd42649f56894a2d4259cecce1137bcec22c9930e3a9488b2ee4b3f2161f46f265771f13b4d64a216ad378bb3e859c2c4a9664faed33274784cacc4861e8ea841ad2ead9789110b3ea743e4faa10244db3b56c244851d123254ea2d6ed5)
(br 89
(k 8 15 0x2d41d45d48a74476623dd190a32f4147b8c30b14e7bc7522a515649c873de167ca5244c55bde3a1ee914853a0c92e839b24fb4512264a3b290ae495ee1cd4e9d97a648e96a1ef0b585294c8f71ef0b07b7bca414ac72adef1d928751091f58ea50953998ec90953993147a665ead13a2e54a10f494048ea5f134c9294151d256f91172f538a4c9d1f036c154a1f5426495b2f84828443e6250d6616a5324528914e8a12655a64ca4285ee57e271d036a94476ba36a929d48c14508fa23b2f4ad3af992adc4fa524a52547d4f85848c4e3a5252911653d44949294ccc65efd12a4049f0c2955688c94d84a044f4a7c7517215287d1028b4e8338953e64a7d05d23b4f3394f43a2d424241ee4e4740ecf2ad338ee1b50f211253ea8419d420e6771358f873a399cab93db5c9cf243c0532d5)
(k 9 13 0x3548e8a16aae48691d5ca5228f213ddaa63ab4828ad216a17badc6a96e24b1d09d82adc435166188b30d42d55c90d42c92c7492ca47b84cc8e425bb555a7716e459322956a1e43ba8e63a543398f2f61895050c94b5948b51299dc963af70fa4c96b2f5692f3544754a4655b2523a8294a0a5a7c750d6aa2c94a3a3060ab51aa23ad5a3847542c719e5ec35ca3c14a8f9287fa644ab242551ea56083e932c111ec36a8835b89723c35cbc94c8423cc94c96a955688f20ab720a4152f6ac241dd56204a547ad43b8fd0f6d54b84758e2546d5dd64284ee4bb549ac051ec35cc7c356121aa770f65288ed1d568f618475828f5a83ebe43d8c747c747c95d8eadc2ddf22acc72de3b2512e1ed6e4751f2f07d5b833aac63a3d86d550847e4a97ca43b98e1dd3211e772dd6a23cb731e4b1d023d329528e775d83e8de8f6389123ca125f095bb555b13276a5a4223c475559db05f219e4623a9186d4764ec18288b122648c7a59ae5e23a8f15a64cbc5b8c92b49299e521825bcf63a10211e6d9ab060aab8f85c99c7ca3d2f14a46b1cb59ac2b467949f223e3a3e51d929faab8985691f2523a0ab1aeae92c758e474abc161ac12523e51d89840c9e0ab71f282845adcc32b65220a8e87d64b048eab61a16c305866b63cbe56a7))))
(br 130
(br 106
(k 8 12 0xab22cc305f1bd5661c7c5189555a5628cc22c51661a3c146959bc8b608cd1f5624ad6e831625b9864746396e6f30d57132121425bcac50d3ebb308c127c4ba1646a858633494c340e4b73fd0b1d12e2acee0cecd8c87725e161dd1a20c8f5bcad16b912250e1e525430f7a1a9eb128450b0c8ea8e160915ba4f3d24e3dd0689ccc2dd222dc5bc5d1743558a1ae45193e9113e4cd434f5222869f4ab044cd434589f429223fd2a3eac576bf0b7494834e87f4a8418859ed2b378b720d169d4089f2542a9233f9f4a390e8b11d5192742d2b4e895c2c7f4a9bc12ba49bd3ab7588256671ed3a5191d20c6745c6450d3f8e9070b29e4fe4a42e2e7f27e3e93a474838badd42b3)
(br 96
(k 9 14 0x1871f2fcd723e95a9c31e57390ab2056a256ff31d2b190ab938f95b8899a25f9335387b27d06ab16e30ca79cae4bb3d06ba2d4e2d54b22e8ca2d0b13ebb0bb5094f614783d986a12564e43dc669aa77f895a9d8e465252568997e53cd4898ff08f498cf2753ce422d7e495a3430c38fa56689355f895a73274d51953d3452917a18d113e7ca9e4e5bcf5566d06f5094e29dfe6391330c9988ba1afc5ba9d56287215c91335c5c9a34311f0b1565c91e8b9165388368add4a272ff23285ae48f91e5c52134686ab5ac743450689943908a19c92b09f55c9c6b8b141add4e4fd2b28e4ae8721055a04935c9ae2ad192dd4f395a8d71ae107398989aabf39466569317685afc5a8c92c517434ac3422cc34791f18f2b4184391ec38984650b47b0c8c88311e971dcb795a2d7224aab0c64fe325ba162e45bc96868b5f83dad49289cc2d2ac312a4d543256a1c2c9fade4a8b6b8879ae418d7a59ec8ccac3d8c6474d71ff2b8c96e8b12b31850a1a95d5c33ce64e206324f5395baad4e9d)
(k 9 16 0x599725a8c350ce4142bf45b5c27e9d9c8b10c73dd635114ad18e8b56bd2c5a8f75885391661a84939ee835c92763cac339350b522e871d8b895a3a58d3dee2c4912728e90948a9c36a3ad12127bad64eab0ab6884f9f25d509274d562bb099906855094a5a80aa5d5d85d1bd86a12d46191749cf755a94da29ab1294fa2d4b106d346b2a1149588b331ea24a55168a963a1eebf35c20c6f58acc5fa566bb0d3b0b10b5f85994f4b8e88496a45acca72fd921438ba4eab0a9c4e2e93a3c8fb1c5598e29c63acc49c874094f63a859ac90b34889d31ca758842d3a5590b4658f5d3e5420ab3398ea568c7450d7e1c5062cc3e91e1f5024eac4a1ad69623d76d7928b50bb2d64e63c4c6391689a9c1bcb529d02325223dca731d42b312243592509862969d22d6a2d576d79ca8c5993d6b8a793886cfc2d4f65d951425573d8f8b5116a73465648493a43170832ed422c290a2daeb514655885a3b291af2ba48bb2ae2611a11a711425d5a85d5290d42d0b2921a55c850629410667559168d5cb4686089c25426894f2b17e474c953a8c8488692b89a85a219ac953acc4796623a648871cd234910ba4a86b95f94e8b97883106d7106b91068988b6bad4214b521e6ba7489d2cf60cf13558d74593f05b0ce6b9ed669d22e56a79c84fd76a12c429d9a344815a88ea14cd1ae539f5620d72ccda91204a4ac40e66ba2e3ad1528429747d1766d50ca425691295664e542c723a29d9ab91425a94a44e7214ad11595350a36a865614a90a2c2a31d52b4686ab08b5f94959893acd133e50b9c8a7216bf0f685962b387855a442aeba7ca842fd1659ac63a2845895d56542b3958930de4fd42b327e8b6ba764ab7)))
(br 140
(br 106
(k 9 14 0x2ec305462c5766111d5899a274a519ab923ab150a2c92a1211d3357258a85160cea1618ad12eb92dd2124a259fe25cc7a7ac419e8e6396ecd418c30de4585ca5c9d61a54378fa28f4f3fd16b118630dfecd47cac2dd068095a0db010978ba54255622559a90a0c4b883242515629730ae5762248328aa8a5425d7309202589424a9bd5623c4a93980a8c255764748f4bae5871f0bb52909305560775d9468d084aee8e8b96e23d8e831212c53a1bc8f2762e84aad5a066c5d56619e4559869d1fe4d5014762ea350c4c0ef438b8b122c858872de7f2516e274cd85c240959dc4c9ad2eda4ec529464a93b4b1764590b4ece6b1486af174189507919d2acd19a8b1174ec844a93a25516b155833c5c12b3566b0c4fe4a4051d8ba8c928fa19c7b61a7433a2e21c9287721c575728cb3a9e672aa2d42b3252379029a8a325c8b2062e4ed6e1873f49c4d6c227692a882ec8b9fa3c50902a3b6c5c3993a5193b45adc724fc61a5c519572708ba18c12848151c5c5591d4984e9631d45adc9e28c235466b08f254de25586ab08d3083c94f30a548d1627d918b1234debb20294a3a87894a469a9dc9dade2e8bab85dc5cc31762ed439aa2dfebf)
(br 126
(k 8 14 0x55c8c6bbfc28c5599cb75997e5393b16653c9e2e7fac422d7e4948b59886a2cab53859a0453966c714e2457e59aae2e28cb1304d72fc2455645a9dfec90f6a189d2e4ad4788fb1c63a9c7f88b4eb5cb3518ff0deab23c5587d2354650c7d4191ec708d294d647ae44ed8e0913051eab36a9c5293a2ad22b38982ec8b5ca347f9761bca755ab43fd1655a757e2b45f93b13ac759965631d0c21feb1295162e49530e3e28eab1068e9874b538bb1631d0cd488a758b25660e6ad2742e4915595a22d768d0ab5687d25576b11621f52246b257e1923354e8d17e6491aad05ba3481a588b5fa7448902a5a95af29)
(br 96
(k 8 11 0x4342168b5f8bf53a744191e6b91335cc614e6b93e23cd7858e428dae81a6a944354e2ed7e20d256b845d0dfe1ae9d08f5d95624473184a741ab66a23c0e71f8ba0c5588b2ae2ea71561f576bf11e86b5e9ab10bf2b55628c3e97f5786855d744598e2fd574d8b856a0c3eafcd7858bf45cb51ae5fa2c12a3e9ee9aa77fb247b8611f4c38984e9bc7d1434ea2d7e16a8f20c3de563fdae2728f4ac47aae2663226b7528d71aef715629c7d63c4c498fabf6487718e830fa8f0a1a747d45afc389062ec9f47b5c9a87d86a9d631d)
(k 9 15 0x7bc2c8bac43dd4a33563351627b976294b16bca4122bf4e96a5085996a55bdd4a2744e96aa54d5631d1661868d29444d869d9a88b2d47fa9d9229c86acc63992a18e830cbf6ba74a516648daeb104eac45296a2fd4b4ed3a816bca45462e2ccbf35e524d44aca59ac90b35296a4e9420fa08e592853ab329c4eb5d631d92a8c7f94e9a8b329c7f98f1308359bde3a0ce7bb1c7fad46b96a53a8d920a14e8d31d0c75087ba4556a511e274bb5f87d2848f08ba6a614798e4eacd062744ea548f0f7479669155ac428d56226a363b264a18e398835d85f1ac7320d46551764851311b75558b148448c4d06670b320e16f71762ee3a85894cfc85bde4a234b1474474f33b11e4888f51c2c20d7247aee2e6118e7f8a12365218ea318f131febf8e83da5cc76486497f2544ca32ec4f8ff63a0d627d1fe308933fe3a1fef764ad686ad0d751855acdee3fc959165d8d71af3b8b88f2fc23d06b335e174d58858accbb16aab0b15997e8b15a5397e6b8bb22d621165dd351b1716a53895a9d16ff15a12566a45664957e6bc2d9219d3f4ac4694a58a568b19a568f71ae8ba6ad41ae8d1af0b08b398bb6bac69b171625d845ac53f6489dac44190258942f79585289d4084ed244ea05633f6bc96522ccd72fcb11462c516157139ca9c2eb3b1728ba8aba35cb32fc22ce6b13de9b1717e589464e9ee2fca7404b145ad427566275ae546262449d13a48a2d7e2fd134adee23caea449d17239a768b58c963ab7))))
(br 135
(br 106
(k 8 14 0x30c46a2cad116a117655863aad43130995588b5c889aac58a0e8b509dc9c892ac6a219b258095522f439084a9264f98486a0e8b5c86725cc72dc4cc7c45c1c639565bc4d428318611d5d9f4304b11c4b92863a8b17250b0c22d0b2ecfa30c2ea2d4325a8861c7c2862e285873d143258093b20e9396f3d23f350995597616e73435174390afc809017e9432028ec2c80bf49097280add16202fd12b9aa730b619352a29a8cb212a211743908992841feae4c9e6033d8b84ac0490aa2512a26511355a164e90b45a864ab3)
(br 91
(k 8 13 0x2ac2ed0e5fc344c57eff0b3978a725eb335d17087599af0baca9427e83688ff6b8912649d21a6393aa15987fa0cb91254868698a1abf2cc7fa1aa745ac435d1644c92a62bf5598e1ae5f94f317f85ab045f94e8b86b245383da8566284459770720ea1b5e4235c53a2c4c8b9489164eacd621667b0ee1dd42285a2bb0d1a1819d1ad129e72182689435392aae2621a59ced0b14e245321cda2ab0e61a33b838ff24a38a75ae1ae3996a710e6ab434ff11ab9a1a2d7f1d0a735d1622d3a3458e2fc50e62d744d2b7f8a71a25a91d54e73132625994ecd073a1afd56f9)
(k 9 15 0x42c8b91d938b31548b9a8b3286bf33616ab1355f9274d50b3291d42d6a9d14e24c4ea1a8b5f90b435672f2261fe5c93b133da56494a8a630b43485b1d662871d3fc8b8771133bd0e3ab907d1e686c75d8b529c8fa545391d3e53a264cf1323a47cb32fc5299e1647d139ac943389723a9aa62909214c53a7714242d66674c880a42775ad0d56ad2262ad2b538ab10d2750e8b5f8ff435ae2267b1f32b07cc7d13418899554e0aa675faac50d7e6b88335c474f9a1afcaabb9392b12b44cb1538675faac2fcd7ab8f6bb24a618bb30e3e24cc3898558f7131fe86cad4e172bb14eab22d7e2aeff43445a75af350fa92a2e1727fafcd7458d12e57622c5cad47cb444951668afd57433880b58bd0d064953129a9a89d98887928978ed0d16bf0a6a5650e3a8b7f85fa2d3ad785b046897234556474b94184e9765598e5c846aada31d8982c63aab08ebfcf7135390b08ea35722e4ff43450dff3158a2c2349aac5724c5febb23e2ce6723b579887fc7467264234ff8eb4517a1aad7e30c3d986a72b4bb6b8951e4cd27442ca1c5d5686a640cf0b5584d62f0118f313ca9445ca74885462e53a453a639721ec2636f4ea65a31d24a2ac50cf2b931e3a0c7419448698e6884d1f54e7998ac422c8e93f17a189329d8e86b2566fd086aee4e1628b21abb7e8d11725a83fc3468b1d66619ec5ca76a19fa8b1a2618c122c68d457230cd163aee3a22c235169d0b33d8d15db1df307)))
(br 145
(br 91
(k 8 12 0xb1419a213f40a0e96d714268c2c5082c60e83688991468d28432a1a28458b45fe836baec6687ba0e56538d51224e943251ab091924091aa71023b90699212d15faac7f8ee21a832e60e3254e29294a6220f29356aa9140497a767fc7498a1ac95fa2c28d324e89914948a7516264495eea524f0b08b5293a1ee8b488654c9a31d355561ae49656b10a75c93a3dd571d0d74069a475ee4ea7f0b2528089d92b55421ccd709158cec429324a5232b0a34cc2c4c9ee66aac7ea2d92b3)
(k 9 15 0xad12b619090ce4ac7d7611fabaac90a12bb5fb54418973dd7e30c5a976d16ba8c21a424d194ced46172b51aa5cb0c5cb44a2c2577070b18b9ae7b95a4ac8fa56a72fcd760855c7cbf2cdaa1565dafc2ad9ac90bb3699aa111f2ccbf55976ad12b2fd1615a79558c92c57635cc6c10bb16266aae3e2851f5f966d5ab92b12b5397e8b1aab39784ba2e6b0b145a3ea71428f90930d2e53828602d58b9eebf29eb312992894c94c19d8c15db5d473506aacc9cb5d461a2830b5344b1949ac5a9a24a612b3838d50ce6bb046a9666ba8c5a9a28484fd244a532284713059258a561a474849a2b15c846a7dab075d85189899eae2650912aa355daabf1aab355c9c1566b1764ba0e3e1425abdc2d50e7bab450b556613ab32ec59ab4c16b82855659d5cd70ca5f8ab51542f715649566ad1066b86bc957ec115630d422cf49405255f8335435759b54ce1aabf0779597ec313a3985aa7445c353240422e02a16aace5e05aa849ca0295aba0c08123ad1b3d246ac052535afc53d67438405ab67939eeb351c2c5d957558234ce4baec344ceab0d14ba8cd62aca32e50608d325466b11a589928b0cd2c4ceab5385dc7c6728c11735469562aa8fcd53d6ac0428ece28e4e0ee30d4e33aac4689f4c88d58aeeaf315f89295749e629924a4aac44cc0424a914e48e96331abaac06728d236192891146b153a02c9598b31aa305462c4c12ce766b0a7589724c57e8b16322e8a18645ae4d14690d64aee0efd))
(br 100
(br 165
(k 8 13 0x2d4b78ba047e83db5d435687314e899b46b94e815bca43f54ec714e1fec1162fd5f84cc9495a9c94a3a92894b354ed75ba2c2128d5b8cd898cd31e0e22eff24a1e483a3e5f1428fa86838bb1d5a13989cd423502b715a2063efd5384d5154691766a0440846a0495488be39ca48e8a1a2e522de62ff5f9171394c62a4e4fd50e3aff11a5b96a29c2c64acd286b54091747d2b296ba8c45cf7859135b81ce03177e86b95b2515b0b23a1ccf722cfa214a714e916695ab701fd2239c5e92538a4ac2911628192bf65223a9a94394c5c2856e7e856ca5133f6a3250a3859354a5fa7922ef763acc27292c7492c4c92c5e6a2cc92a731f858c712e63bfc2fd8225c7f56c5e8629c50e2ebf08b26686b325228c97378c14c93912e1b52240ca54f1f7e93124a4a5258bacc4a62f434ac66c7c92a52304a18ec4d6eab)
(k 9 14 0x15651c7c830cd5dc1c31e0e5587d6096f1319a89841e12c7518848838fb3494aa2849422d5831355ab42dd9a4ec94a3a8b51b5c15a7b898b521486a8c55ab4fe10d9ca8d2f858990cd44e53095b899475fab322649dfe2b451ade5225e28ccd83ca51d166234fd408fd63c4e762b4c12de562528ea5e95adcfd45893ab4b73f48f9facd55a9c8f8fd4be16267154c5fe3fc4c92742aae3a2cc46a8c5dc1c4c91684adc868e655ab652bf16e0e663ca4ff569296b856adc265fa5bca56612ead28c41adc8698e10994a8c40892ca58e8350c1c8e8ff0b540ca44c84aca51d5ac3546d71825691d5b8236528ea6420653250cd236530951afc928c78e9612d49f91d509632594ace7610956ca40b1544ff25948546532563ace560a359c7489909838b51fb25598b328cfd24a84c1d7f292265fbfd7617ec110d5fbf423b513045992a678fc948991f44d5a4a57f0923e5f8ae2ccf67f8a13047bc063a9920249d8259ad5575f))
(br 95
(br 170
(k 9 15 0x49d0d45498bfc3f4c34c889bf51a2644cc9e173504e9c48b838ab22ca6c2d6e1564bd16b70d1519165dc1c97ab51a3fc2ad0b22e86b71a256cbc27966345462dd165dc1d33290a1304fa0e29d2e5162e4a1618fd13a55b04b7688b51fa6f0d749e8649ca79788b25ea7345fa3460e932864c5faff0ab22d4e6893b42c38a2d6ab73485cbf45dab42e5fa1bd314855b4f15a8396eb5097a6a4d602b97ea0ec320e0e28b29aab5b885a7493aadfad14690720e274ab7e9bc838e2938ab7ea4c42d3a55a1b350b39d8b3858b5435165354347d56b729a7ea86ff4cc745396a2d48d08d5aa3c509c60e15642cfaa121645ad56e50c9a88185cbc8588faac8b4688b66845a0d6ab74c88fa3a7d60816b2941a268f14eab0992d686ff56be41014c90161cd63e1871f166458ad5dc1e524bc202999a85c86d8086538cbd267fa5c5598640532379ff5741cb78e91d16e2ee0f294d44d4b745cbc55e6aff908859560de91544c15dccc24260cce92476029917285c264ed5)
(k 9 15 0xa1cd53125f1547c45e6a45d3522e7bc2c4595650addaa41c274e6b77cc9445cfe2ae164687f3dd2f4c91747daa0e71729dfa2ac39a2c27e8ba2e868fa0c494ca50acd6f2907c9aa6d3587ba2e8f2dd435583562f353f4948737cadd66485312423f5131fb4950e2f352268f9fa0937bc5cb5a1ca6e2ad11f8588d3f50b2420fea192cbdaa2b483a342b64b0b7c850c9423cb3132a16ac5d139ac04929629a858c9450d3a47a2f358591f2865bc84518a32c4a12b51e06545adc47c2d3b257c91f455217f816a46a2e92b71465691f42d314cbf41fb57117434c8398feb356845a84b54783f9fa990fe8151840a8c4889d32942b313a5aa2d6f2594b5c0a145bdd1e29c8b9ae8f7eaae1fa8b83898bf49291725cd77ea3c9284e91ad17e868bf5aea341c1ac8b6184e932fd25cbc35d1610745ac45a9aa9925828499344bb1755d0eb249492a3d2f11b0712fa7868a8dae83bf46a97255838a74ab3543aae517434986b942116f735d1f251724e9822adee275af5713a5ccbc4c91735cb945d0c22cc34b84e922ab116b126461a862e55deed59a83066b5706bd266a94a62fd099345560ea771065ca5cd745d0dfe264b5344b396c68a8c589174889d4c9a206d10a5d92ca4d550acc9882869b3d50e2e4c4c10733dcda910da7c9eea1929a2ab092b5ce2175225c8d14c8d1468832925911e7fd0c4953a23d32d75aa2d6f1d))
(k 8 12 0x1ae7b23c6ba8c8fcbc2e4d18e947072027f87b9468335c3fce23fc9346ab65220e46a0c46c0441d17499317fab5f22ccb922eab08f8b92e4b0a32eb5c22d46468c655a942e52e23e2e121344feb983a4c6089715677569aeff8ed0c8095a294ff8e892a3ca31467ca3b012b44ba0e3e4748ec047c8a194ab56623ac116647c95af0b1fe17d1328c55943157133b838ac51ed129e3a3fd291171d1fe3e52940a848e91d8987bca445a7e7bbfe564760ed1418908ab36ca4899ee25689913a1a76431d20e17cff958a189847e272155be55a22e16e5281242859fe4863a1468310295a2ea794a2daeb7))))))))))
(br 125
(br 126
(br 139
(k 9 16 0x12d1769784ba972d0bb96b06b2a50c11569105fd8d1348aee5ad525ec916314f4b408b34b50f17659d2c2ece641967634892d43d6352c579769921e559635da35a33508d2548f24441d2c41a5c256b21cc47b0e8ebb96863895588b12ce964b81cd2ab15dcb5aa648b18e6af274cd0f22449f1870f4a99ab909527586408bb20d22d518631c8b2ed722e4ad3987312abb3355e29caf13e87ae5022acbb68887ae4ad2bcbb226cb48a34578cd5395a29cb32bcab48b24214bb13ca711e65a4506254a732d5eb19ad44a58ab23d2252cf74bd82041966cb23d232d4bd235883de8b23494598b1435172f648a5a5cc70b196c3c58aedab190b935cbb2b456b24e231cf735cc9408b325caf0b35f8a5a952abb08d205725685b52c29459a9a5e7312f64a1566f74884652af70b1a35171529c458a89cdee3dcafb1a444b98e135a8b1ca5935a8bdce6ad122638854595ec908d4a8b1a544f0e659a465a1cd1657aed6329)
(k 9 15 0x10f0972329f6089f43d630d053ce5a64c453ac61eb31a21a263cb47b896a558e1772d689314b61b595890f2633f15992860d665a9c82ed0fa486521e9fc548795ad34ad6662c7528bb43c29662162b396b1d0d6a9254349c8b192b1d9250c40d44a1a6eb13449b8489a3399f8d397c4c43cf734cb31a6c7288ca35d3731d9325137344b3878b3698298ce4f17664994599ec2052ad363c7e6b0b12f26ef78484588122d4f3f2a63265e2329ca467ef75985394d8cac4454a758a2c3558214f071d48394e9f588a7648d52c52f33065a7d6225ea741d92af1451aa2b32d1168d58cc60ebb86883aec11ab94b8955797613ab37bcd4107419970920ebb27a2ab168c8c5c9ae5d83885d9852a8d568bb2b5923dcd71eeb93250225c3dbdc4cd2e0e7510853d9ddeead08d5787d45b245b66611a9511a8b83aed624fd2f097962c99fa1c2c4579a72f64a9c5d9a70710d9c83ccc442d199fa9418443a167eb1568246932f64bdd662b4598bb5c8469c55a8708d1a65da966220d0295172648c91a68d56bdc8a94e41d760faa76484aacc9a93b86a0c478f74a8f786a6a7356ac58f29))
(br 106
(br 135
(k 9 15 0xa714ebf2e4cb24c5453143b4c5c9cc5c94e9887950b0c2e5262e5a625c34d2aa761cac6195a139565728b17ed312ec350849a8469a9d822328b1cd630d098aa2671cc143133b836d450e7f9a8204b69d1cc8b8c9070e6a715d9889aa86a28769acc295565d986069a963298967151b3cbe6a87598ab34c55b0c244e669ab42fa4a4e5250f7314aacd8f0b0a7988a78c8509635117e58cc425d425387358c661a1628b0b18ca62ad0cd1ee32a763bfc32d2f5acbb968a5a0c3fb0c732ee4a20cb310220d42c39a95d0f71229552d3420ebb351664d4cb4bd863dcb141d44559065d8bb162a12fd1617e51194a8a34e743989314d41834b4a8975f96230cb366d3445840b0d2e1e4b1398951feb15dd46331702cd0ad350853b4d821a6a19c82363ea125e2455b519a82fc6f56d44c1079598975fa865a2cc5689928566871861fcd3598d35da54286875d9265389527566cd2169aa8669afe62f9)
(br 123
(k 8 11 0x48c91a0a26cb984858a6cab0975c9628334e172b20e8289ca56a11334d9253987369ab61615a55ce4157395089b34d5b2989b1c28434c8b50ae425d36b10ee25c9e0734a9067b6384db1da6ad948c10be334974dac4136834b98ead12620d2e545164e441a53514d89ca6c9769ae6570d1225c896c2c96cd5622c4a11632b08b589569109741892a44e6ad94830d4b0b091558cb20c7356a7f3598863091558b94f9295accb569cc495295c94b25c489cd5a83142284b94fb0ea317)
(br 153
(k 8 14 0x1374bc2c51d2f191a626d770721212e58cbe32232c182a7c14ea14f866d457213f07232a76088394e8307d2167e9f2168c8cd4d9d5622e453b05a611e25519a39fe870ffa8a462c653075d820d030b4d52948c91cdc2c52a9188cb060b470c12c656ff0b92c4d34f95b2f4bc3412e44da6a760883a6c1fe871fe8fa5ce242d13489315460ead5dbe413a712268299a91558a56091326a51e3242d1945ac485962215398299a19c4e8cf3989aad42232b133424ac14d9a651e33051474e50633c4d4e163191630d1064d91e86c4c3d93634e6e83c2c42d0e4d59a136a124626f923e89bfd5ac7)
(k 9 16 0x3e44188361c5c21a66a6d622449f5f843c35175c850937192730b5985f98c86a469b0b98ca4c22f354650b21a9b5c93512986d0ca1c2d1958a0c4649b5088128450a7d72c34bcfc86a328983bac4f918258a54b38589727c4d50eb309785be63e123869f2977f89b48d0d060962957fc668e4c44ab044592ab112a4b91b6b2626099c04a9fd636339a266189aac5668f12242d620958cac696cb8b8ff1f3430ada8a3495923868c17ca6ca1839c5c59be6970b83aec5290544c95295821634341c9b2acc31139c99a58a0d4218c9292a15385a552241d6273050c6507a599a20e7f0f31958a0c558793fc914d97713568cd2540f683b353a46466d452a8103f99c8366ad652e0ea126a2ee3247d3f8589dc2e0eb159b1c4ba0a4153e7c8b912ea112f4bab61a23e97d9c8cd1d6612a4091350acc1ed2224626ad638f94347cd2c41656bb83b4c21691a0c930a8ae53ec31622469f5f92325f0d5c8832161dd372b59a2e7e262f914ab58b323d0e42d234bcfc48e1a14958a6d194d5662b5f3472568689b4adf3075d856cbc97c3453be44c8875295ab369913334bb2944889d829622c59aa7095a059a528832ed62b310b5890b669254a4b11769189ab58f09))))
(br 131
(br 105
(k 8 13 0x2cc5992d45414295acce58ea511563a1ac922a86a42ff1ee2b5678a88a9ef2b5982e91b2b32430ab426e67670a9ce54a56bdd8e1722e4af50a0cbb2a250ab4578f741a0429d1a1c52a568af2ed42c986846cac4356a24d3a1425ca0c5c99d1b3912a5292b4cd1abb12f54ce620d662ccc75282d4af9c9769515353ca19cb1d1aad90ca463939272813065615360cae1a09d60cac5a85124d3b392ee43050955d90a212851425ace425542bb948c928450ad4579773313a508b52ed832d9289d1824bc2ecb549a550b0d1825dcb61e52cc11febb1768d2d43fc939ca7642f9)
(br 133
(k 8 13 0x20b391627312b7cb34419a27c8f959d2c5661a7f96fa1873132d13e4564ba52ace96bb05284dbe55b4b14a58ced433984e4f656d2d6620b39334bb61b1c4a62e2c4c395a964349882c4e6a7a5653170c98682c5069594cad4b5d82b4a1186c1aca94c915ecd18615a64ced66b163c5458894a2abf688b91aebf038a6eaab1868ff21a4fac5f22545362a1628394b44829924148a8c935ce6b194c3494ab2a599a35cad0f72539be55e0672be529520a2ce990ba3e91ab194b4494be4a68b1948535634914d53d2b299189f1dcc1255930d5d8a52c41d49f5094abb0c18299a9b0af27ca55c95a1929541464b35367363ccc9c99215a64ca58e4e46ba7329688b148c2e466ac4a68b0b92be7266a0ca2a72b3958c95445660a64ce4162736b95a648ad106a116681166c99cca61af7)
(br 77
(k 8 14 0x4cc8c25aff1334aca57641499ca55e87859ca5ef2b1627f82349d58a0cd70834695aaf106295ae544b356bdc5284ca551a11b4356aee520b12e59a713044e9231ed9aaf13af72ee0b210429829cc15721cd1533562325230669927130667050c91aeb199ca55e87858a0c58b5c5c966ad1ae214afce64210ab92c4c195c15ee29b3341432458a436fa185c92a8d2c6672948d770d1156488d266c909992a832ed1a5295b2110252bde5219a4e94a234cdacc849b87ba5cb4296426089f1ecc12eea33382b1c5bccd589372521ce6e1cc81a9c842b49d3264a2a659a042b6a67313a933fe434b0e666ccd5e28e90d0c86893949ff335d830667053344e99a56c858e11a2bd9b210c1458cd578e7370fe2bd9a51d5f59553278852b4e69d19ac710a2bd9a5d9390b12ee8e9912aad176c196c361ef9)
(k 9 13 0x2e4b524295ac4569630f04f8934ec860a1627322e52f71154856245d0d64820c931cd3a66c860a20c64a4c689ecc30952747b99a2ab194abc28456ac6522b5f213ead64b1c90a461a4254ad176424850d99ac652485f2bb12d5890f0e682bdd3e20a9f24294ac55e242f722e7cd2d262d4243054a572f714a4860a4e51594abc8a9ee87ac4949f2529fec745898a431724305056c8491cb56329086ac65a9092d43486ab526f95d8b32b2bb15b213fcc90b15d8c7928d727cbb90c1458864accb1639390b358a15ee286b15dca45d98e18224d5abb8b92b848c7126bb9081cd5e56cdc9d85da56570d16649a761ef9a89fc48d0d186498b12b49f39c85ee2c47f9217cab44ac4ece652c36384253d4e5f31f4a484cac4ae52256677fc8413e6742643235d849c3c1ce1a48c42a73296889309ec315a589ce42f70f74855a4b51558986c727245c20d4256c343dd063db1e52173051722850656ca642af1a257852a0c7fb456243490bdd0f5f915485390489c62a42842bdcc79cca5728b1314862e4860a4b5217c82e9a250c353312a63c542b4f296ac6284a50e2b9458ad2e55f2194aee864849cca4498b510ab1458ad39c3c07386ab652f70f719a22cf742ac439ab50607396ac49ca9d86c720a126797c8ad4862e35cad0ff86ce652af0ad4ac639ff1f485f2828499865d0e649ab4499ff218b8a11f263ab509256a1c853394aeea28d))))
(br 101
(k 9 15 0x1054bcd111544d5af915b172464d422c8d35c9f82c85159b83fd05909134d5f3374bc4699211b5320daf17a5abca3868a731348dfe1434d69646c848c86f2961614a2548f58c648da5cb62ebb20a8584bcbcb18c92908d9488d82cdc4153a20a975c95a6bcbe422c505077579169189f4e60a8d20a2c55f0b20a5889f13e45ac57611b294152f4713e2c5926b84d54f554e43b94ec911639b5d5e2b50b2529ab5d2f2f8690d21b3513e25e8f0521a25cbb82a34415399bc2da244c58c5450d630d2268a84bcbe1aad056a5caf86897abe2627c58a2e2a8d22a978b52b464ab2af9bc2df3332ce9b96616337688b12a24c90258cd4d1485fe22a98a5a4b5630b0b1a1a342ac81859314654a4c55146859c6429d87372330d58d34435662a22548b9888b589ce86c91313445d90ab1b492f4c521106968734e91657ac6ba2769624cb3296c3a8cd62e1cc8591b330e64b9212c5ae4862f4329a44e5e2b43f916b1a1839a5a42ac439ab66a1863995e950e6b1858898e6b505739ac439a26af46cdc25c60a144b4fe45ac6864b66a16b513443f9761e4e61cd1657ac51b0d09dafe5a1869544e720c156a4c59d1733858cb51739aac8ba1bfdf30f1392722b4feb30a51728d9cb46268c9514cc2bd1b3916a2667358b5c27899a5e7b3b966ad0ad23672c9868c934497a66273338cc344d53a528a1a548b13a52cbdaf218282a2956b8956493c4bdae1ed5a1cc57ce59277096abe72d10c91927397ace16232274a59ab0c39916465514b506b12342ad1a4d5514b5629115e3988352c2c522734a8489cd66ad11a4369a2a30d9ac3c8695d2628516673a282b48d94a145595e58929568af469cea24d458857a451b29a5b262ef7)
(br 96
(br 124
(k 9 14 0x8f8ba1f2d48487a272f296638d744c5d95b17909171ae8b14256d2ca3886a54ad8baec56b1e2a4bd151264197635d632d15a275af218789731d1325f0f1565887d5096118f3956c542853a1765d2665d8e69356c84e34310d9fa1e6393a4fd47535395682561f2d20a89ce6a22bc5452f3f14e51d2f331567fa1a256730f20a2b642c73d89bc5463c7c638bb31e124ce0b2512e63c4d1e25d134848692a2c4fa25cc756c5412b0d1f4ad8a83eac4bf12e5da565a90c3e861b49d4250d09799c4c53a6e4b5394e9492273986c3e5e9b21a4ccac89599d362a4551f44d054be7208f9bccc5095ac7928bb31c5884bac5364accc4d8c7568af2ed2a7312e5093631d1e2eca1a5c8f4ab0c23d258b9ae11f594154b9ba0e5b0b12a5a8ff22633d1d3707d8aa2690a5e9731d4218f0f064a562a89a3c868858789d90887a14879927d84cbd4ed3)
(k 9 16 0x45c8690d7fa6cd30818b85dafcf7868d74552d3dda21153cabc6ba852a434bf22e4ce1ad75ac2c13715a192112b158b856cc4688a163ce42b58f2508f639a20e6c718e4acd39bce52a0fe4d916d134e5f2d859434251925a1a6c78a8c30d321ec34ab1e32ff09ba5cd74a9197b89535cf76883990f6184fd1fac94c8fa3da69524a23e32f763c2c4c52d4561643cf78cc5e9aa52329088ccbd439194313d2b687170ad4f9020739bcb52a63c2eb24641173f8c93fa1c344552d9b897266d7232f78698f0b25a4c50d3dd15a1887cc50d45441cb6161775331c41bdc50d070f8cc5e9ab11ee35c4f956f7859fe04da555b150fa44c7312a9b11ed356c2d8e1775117624cab1cdef31287150bba692f1064bce74d7bc662e2fc7bc5d232622558e9989b22c5dc5e1e1cdef4322685ce44cd3621f19498f7399a72f86b249284ec950d99913434c715e4197631caf2ecff179692521b2f0b9a6a96a2cac2758e51d2f86cce3225a3695d4ec9428e9d92b1c528da4de16d1848559724ebdc13af78c84ebdd3785a5485a32a6828903194e89bc2e5ac703dd1e3218f330afa9bde5612664a6c53b4e5f0d9c8d729c9b272a1aacff0f73f9434dcdc9792f4dcd7a19434bca54d92f69cb469abe09f57cdc97126f7a189712e999ee69a7cd797c341af2f24697ce63227e7b0973ddaf2f4d89b25ed74cc1c49b4590699a5c2950649936f7a192f69a764305))
(br 86
(br 124
(k 8 13 0xa5a6685c5433898b1d0d3fcf70f06b99e1619cc93892d48a5487a2a1ecc90ee639927118e31cce9185b343fd5e338c74695387c8446992a8818eab28cd48d489290972be6e63c2d355094b4fc3fd5e1426763cd6431315e638b1848bb31e260bb63cfc579475d8bb63c266a2bc52e2ebb2264cd62c785c94498b32429357889a1a97324939989b5449a85ad45269d0b14c66b0d87cbc05d589fe8324c8a92189d2c2567fac61a2c62a2c627334b8930ee8baac5583ccc5fe544318a7314853a971fe44cd75599c9896224e4273878c91334b59aff192335fe730ce1fe7799c4c298f266a424842847929cce269b0649ff3f8aa2e33496ac41ccbb218782a93a47d2c14c69a39ff3389a0d8e1372b095948939f88698f33a3c5410e839fc2c31e6626ac79fc4c6b8878688744c5363c3c8a89390c5d7743)
(br 151
(k 6 9 0x732421cd929507f266971cd62142af64c342bc4abde1a2bc90aa30f12af78ba4c9089a9cd3ed30735299287826cb639c945296a2c592957b84352139bdda6b3)
(k 9 14 0x4d4578b99f9ef1926a648c94a889a424849099d1b3507b578ce69b258eff12a18e8d11a5988d63b4e421a67ba34698d37bacc7ba6e284c9a98af106f714290b4d1ac78985798e7b9a67b07b5791331c9569869b1dee8d86ca47b87bca4c989834def2b4a89534c43592f74f8a5a0c52b4c52a84698fe578e6c95983fe26255a67b88fc4e6a8d1594a84aa26674889fabb1350a943dce626e260ce47c4c955988f44c9569b258f0b1334fc58bde6a0872c67e52d234fd2b7bacca98956481ce127bcd562c79490f3dc3dd6243c1cd62f79aa7c879eeb309122652deea1528732cc55ccd621a73712b0f64b1e1617647ac4908f758cd431cbb2bcf74854a648c72ec4191e7358c645d8bb39854696bb1630f3dd06454bb43cf70b13dd1f4b59c2e2f250c966a427b87fa5cbb588949624f3fe6e26a64bdd0f0af94ccc58aee264a486a2e64d4442d76879ee43c46aec94bde1a2ec5d8e70f3de2f3102be2e8d9a8a526e2be2e1cdee8d94c8407fa0e7f19090cd65a4ce329d4b92345d0b0c3190c2468348c229ca5234ba6dee4851910f8b9552d5dac52a3dc4d666162839f839cd61e0739aa0def0b27e2bc58a42738784e97247a0c279cdef174f91945cf70918cc4c57c8412b15ac8ff42d1545e964ce261565d95e5d908a38912866a837bca41072142c7b873558795dca4ba22e830918990ebb266878f2969ee739a92927f1925a0e72999aadfeb11ee3c87bc4d429091345c44cb129c2d7644c8bc8556a52c64d4ff998b116295398793349515f134d90d16315129869318abfca5a2b1741b258f43)))
(k 9 16 0x2ec61b4cf70b1163357b8539366bcfca3aec53b4c2c66af782a7c26e32105a3ac576052c260b476992b44c95c649a8b1a4a570542deeb31864647d275622e4b147c58bde1625459a74a513a3349db0ae42ee164fd86a10e64e93566866c66663347d7b90b96ac60ac70a52c58e284a384ac2eb2b15d89f98eb116225ab163c2e2a1429aa0420ec639c148ca16a516626a4aa15061944d6c69139ac5ef170d7a1885ac6662d4898ce6b92d8ba8484a7e96ac576176a11669d13ab16389d2d41d4c91865d8486d042cdd86439762a0da4ed1cc789a85a6f9252908f72bcbb12161d2c45ac49894290929589fe2e1fc899218baedf210a5d07f509b45f9661ccca9d3366a4d5430f759ca457976f94d88a9eeb3050c5513a38b59bbe5a621e2c5ef2b21e4adeeb30d39bbe4254cd52c98ab27ccb5764c61e534a5ca5ef17858b345c24df259c244353542d8645c619670b1af0927230cb34f9926bc355e35c4992b4d4c9919670d1670942d173f1f23e6121625f8ea649ae8b0c919ad757a6e1a1926ba2e17331663261a2ccc98b8b52c43450d6bb0c64ace16f70af2ce6a2cd3626c4d9cc5aa4c1cd2a4f9a2c39b935166f94e88d1a298a733516658a6e1b0f1354f85252264ca5669090f0fa4eacc84a264de1eb57cb4e5e99)))))))
(br 133
(br 104
(br 130
(k 9 14 0x608f749d968510f49cf765a342dcb3489ae959273dd2a2fc33c9c2e5770908f2e5065fbdd0a2acbb35d2b5a82ed1e63a84b518e55a544ccf749e566b8c732e1ea50d74adee938bb4ae674d36c94244d70a3999ee852ed1b290833dd334282164e8335c99aee530d18265832d4b4992a4e31c23d8265a952999c7413e55975760babb5a8c71847316727528c7296b324611e9511ea12eaee0e27c63c0445cc724e63c0463aed2a24f0152c948ea0293859a3c48a02c7a58a5a5486c8d77075192f4fd4b0732ee53430bb508a30a5906a183aed1a13f93c04d752d840ba35cdb511af4952c9431d422ad6a2444ac5d558e54a08393aac5598ea32ed1b4d5b857a7c5a90f28caf529373dd0f4ad7450d37879cc4dea227d2ba6c9c45c9f26cb94688f4aaed9611eab1564091e2248f39a8c28c6b9ccb931cba2bc9b13ea340a5495a02b4818e7349cd301b088f20eb21078e9af4b1472726e8fa0e73a8a95832d)
(br 135
(k 8 12 0x12d61cdc4aaac6b9863dd6652d495fa7422d662b2c39bcbc31cf74d82858f2518f2d59892cb5624b5394bdf2265250fe2651692afe3ab709b4e841ce65a2943dd064d9565fa766a274255364185dd0d7f2d7c9430bba1afe3ac10b94d9565982fd56d713ab34c88fa6cbb11f35d2a50d7eab4686baacb30ff4c8ab2e45caed1a49d3abf8e8ab20c1ccee50c7b7b88d5ba6c2557219d5649c8524e674eafc10a19ce7510ce3dcc53ab358bf4166f752898a0cb316673588a1afc5264a526ae0e6770e667a1ac55607352c9459cb47e839a4eb14e9550e74346cd450d7f1d5c9394c41dece7bd0dfe13657ccc5455510b595887d50d7e13b317ba0c3784aa7cfec30afac9555444dd9c1f4ee8bd65622c4af7b9ce6ecb)
(br 95
(k 8 13 0x226b732c7e96eb3182455fa2469b5b87ed549bc7507099948ff8eb5e668b22e25307aaa3a09b132fd2bcdc455f2949158eade7e22b070478ba0e4a56e910fd8ba0f0109d8388d2ad6f1da58ab11a9d11a91907494cb96a0425a810be8d9a9f29f13a123294684bd3b3513b294cd542047ea366b011325a93a41c47d351b1d93a8c918b125a9bcd53e13b2548c4c90ac32464d64a26652b36bbdc35d1711f27928992c4988ab2e4ff9aa35fa454b9262ff8387fc1c3fe664d64efdaa93f35c27d972724e4352999c1e4608f2ad2af90fd32c49cd72ea3d2ab12b29a91749d569495932d0d2b291997293ea644d54d9391749dfa24e5320c9da975910e419172383a365abb)
(br 90
(k 8 12 0x35d270afa5adcc10f783acc4b56252d23838b15baec08f8eac64e27280a1c9c9134bd4a23b334b52758a747c9629557839975235d9377bb2c54d96272b332c8ea03073788bb2d432531305da3cf794c1d061771722727559172a67cc1c55aec10e83cb5f30120e598b720d5623483a951f1d11e4756644d4341ca6962ac4e501ab8835b9ef5910665ac45ba4e4e60f1d13f47d079c8cb2cd772991846a149f91a425274b434903153ed3445a7e46959528812b2732266f7cce43dcfa273593dd06564438e693be4a547a7c1272ecb5f3010a594b5bd34c14953941889235960e759182a547c766ea3)
(k 9 13 0x13626d0745996b9099c1d16b11ee2c44b656f745adc7ba0e41d1d5893947448a73294356ea31314a4d74c92a20c4fd6e9b1967ea556232d0d51aec296c161863add6647ca5c1d4623c4e6b2c714658a764a30ca5aed2a0995994739051b1e731d03eca53241d1abb89889b0495a26b714644d77171464a6272716ef711e5645da361a3e4b14ec1d061829b13ab3139272b3839828b1fe35e52608835babc495622523fe72b741cc189841a64ff4aaec456724b420d027d0834e56e5da365220e1a2348eac53aa39184cac444d8eb71323dd4ac112a58982214c17b8b12144d916c163841b055ec311a4b5152dd0623437be6722dcb12748d8ea8e6ea10fd32c67ab96e6b913033d9d46cb938c73045791e7e996951274e91d7e8476669392aaf65ac4143393f55e3049c91ab763c4c2951e13a46c749f65886aaa9d29543404b745d06a39b85ba722de96af0914069628c2526b51a5672c7226162fd2652abb1ae35cc12b2cb2dd5e2dd8e23c2396e8351cdc659ae2562a14d5b9fb1d35e9644cb711f35dfa955dc5c23ccb4a835c7ccb518fd32d62122fd4e52989c9e5aab)))))
(br 89
(br 105
(k 9 17 0x93ce48ebdc11ec97bab43255a5294249c8ece53ab70c9434f99c8c93e663070aca3b315289164bf4988a112b3193b549c8475059ca744190fa4a956e15914662a57e843cfc256570f6a8b741c4e91d52992fd0fd8e840a748ca945292ac928672f7a7a2c6a9929489fcb692089dae732d326c21928157489cd44d6c220d13b5ca4f909a4b5294d68a55a5f49489131f4ab35496be456889cb4adb5ca542575353e4d50f714da2adcfd356ba9a9f2830f79c9aa21c94add0f3ddfa5160e1aa7d2b49d97d242b5aa97887bf45da1ed5439ee3e496dae0e9598889ce464bf493dac2fc87878185423cd764ed580a644a4f920305938b91294c9f2a11f2264c94acc65e1519599222c96d4672812729492d7ca847ca920def93252b3125b0183ad45254a5692b324898c926a64ae8c79a8c726692ad97887a56a507d98a02990c226a7980ab5aa52444e5e56d4f123137bcd5fb09042ab44d5eea51357ba7443935939357ba647c95a25ad54c93b52c8ed4c9498f4921e939ef35529866216e9ac7453c5b9f53b053e449cca96a649389788cbdd1f3510e35d24a24d5494a45261e939949cc6505338c74165aa51497ea5a4a84aa3cc73eb252220a4ab1d071579ac3c6aa0a6488f08f5acb5f2325059ac9e024a4a508b21d4b5d15d979ee3552b2b087878d52664e294997bcd44e8bb96be54325)
(br 135
(k 9 15 0x10a64962668b13dd4ab70ce6696206714e02a52c4f25250149592fd2962c6922932f4ecce16f4b3f8fd1fa26acb3cd4492a3250d2f49692b11fa26b4316b2f4c96e0f24ccd597313992f17eb7459492b53929284bf42c5fb25a9a743dd4a24aa19fc6b9257b9cc3356a264b5a1a4a67568a1a03050de618c33f84cd0ce6b13dd96212a107f489eead262aaa7448b3495845d0e927ba956e2644aa94c90e63343998767338812fccd6b9ef35026a7319d2a810be33a469249535a1c5dfaab079528791ed622d4255052c4e71714a82873589dc4094af765858d250911639c5d6eb90a53261208750a944ab264a2744a93a8112a4c4f2a512ab116280936c97e8a52c5174247e8ab2854b255bb1c26b013c898d750e20d2522d620835d95f2527e1bc7963b0c8c935808a54d49aac45790681a888398c5d2a20cbf095418f25fd446697e20cc44187337916b14e83f4f30126a4a8775f90f314c83e99a4fe3a851869d31c929fc9ca0a21e5e4bc438ef431ee9626a871bc7b66abc20cfa4e852c5cc78ea2d42d5)
(br 123
(k 9 17 0x4966a2b47e9ee52d711e8396f1d1ae8ead41439aa525d1468129494add0613a63ab48eade9626495a04418d7a5a956a16f4b0cb48a124e45ba45325aa4b272129296a13d3245cad5649c2453208691296939fd62ad162948fd9ab5c2c5fa83c757f2d1252b42ad962fc39a0d5ab19a8b5272a31394e96acb4088b2acb5272a3092d2d8e41956ad2569cb2d4a2c495ca4296912fcaba6a7292c756f1913a5aa524c8a50f2999a8b595855cd44d54a2ad33094886bafc7e96eab2d5024a51d0ad4c84a6af3915b4b92cd542274a31cc8b30c44dfb0914b5f95755897d2c3f45119d5650d5e6a95c956323045cad6e24f0d4aca5d260e49c5acac4ad434193555ac5961622766ad724f2b928a52748b1494d64a9114f45922ab10641d166192b92a86730519647909264e652543117509630d15b5864e66a0430a4e8f07ec5ea6a19cca1a0e22e73050a99ce2e5a8ad15a733368622e7319419294b5073f57e53c96c9c39d5cfd4e5561cc7ea2cb51457ec26460c7508b54a83f984b547ab429261569221f542b707d58847ac54a52522fd149a9852522fda2ac229e9544c245fa22c735bd26524a51d26a7398a6696c9)
(br 147
(k 9 16 0x9a8b13783fb1d4aad0419749c9bdf220d624049ca4a8340a8c4e64a37b54a590d5d90d204d551a6415a8e9af4b2c4fe52c8351adc25513404bb07d869aa80a8d3284c8c8482c5fa6a9fc32d62732265899b091f32512a4949532d629996aac19a51be49937823e02f92732940855d35295282855a23cab80be47ca5280a644960281252a5a584e5468114665a94435429991ad4102b5838b17e89d1f2555633548d5a15a9120292a84495ae4963a9d5b8a1475016a813292a75231d0a1265ab01129535021229d4c8996ad55464347c96a4d53225afd495628f06f5552d479622c52a10f3548d32d55dafc978569fa832ae2620d09146b5669092657e14639a6466ad40ce80bf66b0991856891b0b2c58522fd08f245fb0928aa484a9628f7cc940e6ad32d2a2029522411cba815191eb502b91e955d92f39898c34811cd4699968c71fc730fa5aa3c47949404e69923a96c1ca29564b4af6387d292a8ac32d4251f2529e4b6922660226439a3e12fda5b240f6b12849194891284518a3509be7212ba6adccb256d58b92f32cd5849452032f256434b950d341ec51a869e95ce56a15335c64d850196d2c578da6693b3506693b35a7881176a1244558dec7a9ce64b05)
(k 9 15 0x10147cb71923256a7cc1c508a1589151fa839ab2d8e8811cc968b10ae47a44817edbc424e64b5253f502949fd920e6c925e9ac26031722e8389cc7d0737866a1cb741d174188e9bc26b098ba0e3211f2e94a47d022849ca050137cb4408f980d2d6a1298bd2c8b99b0921a8b89b8f90745d06584b741e972d64864a4a4056b2d4264757051a0d02808d51aacd256669bd42204a519ad58c9154e483a2f2d4bc5688350b3592202455435910d64886a64d550cbc28d02205926ab36464e4ad404569aa2b450b550f57050ca55ad720229481495922d44a65ec94c848ca55a10250cb5ab170c92d42b4d5a8c5c6abe65b07a5abc0b596d0d238386aa0b091220d589a0e772d8b8d70a31628f12d3256315929351632d6a80fe735191ec97ec5c92858a3cd596864bf4a29726acb692174d57cc1e9622ec9192b120ea13f42b48b90786a654220e7312a8f648a10737cc056b2dabaec176839bc9283fc5d5a475aa5b88eac31783d2e5a45d2f1bc8ea0241e734b8292d4251722a7ea0e6f11f25b079288b23c6b1bc73454518b14054afd8bd2d9242419b572de5a202fd14248ade971755b1c227396a8a35a8a32dc66b563228cb731c51bf5923560a146b70ee354a32ed0e8b8a35bcb44384a50e8ba8cbb568a32ec84b35aa19a6aa8d6f1908b5bc1506176d51aa252ad212d58c8d5829012b56a87101979fa0a523a8c37c14a16ac5c186d5509392b423e2efd64b1c53d1620e0a20cc7508811068b1138bb1d92b7a58fd354809623f4d529e569fa255326aabc6ab0cce28cad3f50f570a13269e20d0132612136c945ade46202132d55da1c6a84cb55761bc64a028108166899324814895d4717033a05221f49d4c88310d355631d3250145add7f3f)))))
(br 99
(br 77
(k 8 14 0x1832d2849bb250f12e3f592731922848eb266ea31ee2961e3dd4b8989b9d481518f743cb729444cf73693a66a0556254cd14a56a0a2b52a2bd07669cca5c4c41d1fa58759ba8d932526e64864cdd461f2a110f5090f30cd489bfc14d42a50e61c4508e2cd3e937284c2c95691325cab1022b54b376a83e50252cdc295430522a928fa0e6ad9bb260e2568c895a3aa59ba5cab1027c89552c3c9a88f4089f1cd3952c141e54a4a861568fac960ccc66a0a3366e43cc13544790521d826acde6625c2955a809933751864cbd37064a5e5e7ecfc569aaf789c246a93a11aa33554221446a0a8f5c84fbe4d521e816090714b5093982a3c40a02a31022267bc754280b541b51d5083cc753927e5a1f51d8c842a7c36ce60a1f4850a67987b054ac3)
(k 9 14 0x10708b9bd1e2c4a71311e23e271943c84a6650d1e236264251323c4245f8994344cb147a36323f496c95090614950935c4c52e2e2149537c1c1e4751a66e1834b18284cdcc244cde8f64a8c3f44b4a7250e7098f8a1c5c2249535a3e47c6b48c94aac2626ab2568384e4d52fa8c308de8f8984e92a4887b0c2b71bd1ed520e22491358c14b51947a941ac8551873214751bc89a02611f51e47c39a3c839bd2ac99292f1dc49c739ba3c9aa5e25e6e3b95d52452cd51f1384b4c44d5a44c7eac5194151e2960e41c27e0a4bb04305194b90709c9bd3a52b060a8f618b70a52b4b735c4c25e1261c7c5798643517071161746f1d64a1d5864255a5442732d95913227258e8288df254255ac152a3da6b91169993342420489214a7258991f23d072720de8f9294b83c4d764744a902af49457c24a186495b3314d8b83a97eba1d64b1d9ba3c4ed4b929372ac6a95d9c9be660ea4698492a726f47880abd1d12747e728ec950935c4c494d611e7cc943351535c5e6e44c4e60a335922b52d7cc943365a8ac5cdf075193305d21cc221ca72515b091826aa5e1165f7bcac478326bb2f84c7c2aa8eb54564ea3ece546324ad8492711e9c95a565aa8ed74a8a97353e64b1307cadc47a964a295170769833503010ea46ce43e469a6e7526a8d0cd4091a6b9cc4c4294a0d67525c9aa1e26c119a27266abc8e9ae3e2ac871434de721a73935a8e26d523a4ce0a1bc979686d286456271da592f08ece67f1306d52c7da61253565630673330c1529b49286f295831d9ba3c23c6f9688513ecd1f29594b3911e51917159b91511a4094b3969c1d86a1))
(br 124
(br 105
(k 7 10 0x5a982a31aa3e925acadc21d825b89f4056a2b339405868f11e609aa304d5aca5f2b129578955d8b52bcb72ee4e29b274e4bb52e5b0715597a0e9290d0b73e8675a90761a04779cc4c0faa327d822dc4ccbc87b5493c9422e5b07508c141c49d3f2f036c9e03255a92743d3abf)
(br 135
(k 7 12 0x19a39ab4bf045d0d6ed71ae35e867f9aabb0bb2dd32212ad28697adce6286255ae9bab422c7fd252b6b8539bb06669b0ff668ffa18812748fa86ab608b13349ca5737116ff1434c59aab5b85dab4bf6aa0c50d36275ae20b2d08b50afdaac3064cc458b5e6626439ad496b0e86286830b52b4409aec14b95557ccc5a95a15e951dd6273098a556a0fe9558b0e6e50c98ad44ab0dfe12e5f9314aab5aacb)
(br 150
(k 9 16 0x970b74c96a92aec479ae08d58b5d762569709797b5c479aa25d5a29ab5a5d83371423795e5dc1d364dcbb16a569179892b2b33760a5d973324e47ca5c1d760952c55aab6b897a0eaf2ec4bdae3066e83ccd3622e35d339babc8baed967323e19a8f92eb741e962b46a95a60cdc57c1e6612ead26e47d434bb0445ade7e1aa3356eaf15a17e66ade9a9ca4b27558ad26e2b33799abd9649ccb086abe2e2564e7fcac8b9fed716e43d0c48942569aa284ad2d4da3546aaa7252d41cea654dfe994ac7c568cd52d325888f508b1286b252d6e284c164899a2dff075da0c478af07fa0d42bb8384b86741d5ea16a883abc97106bb1769b0ff5db5d822d458abd96c3186459330c960a4a6a8579fe93d4d3f22e72839b84fe72834042d45dc5d0625c9fce4d6958f9552ec5dc5ca5a2e0e20260ad41d583170c12c61a47d5616b010d23cb04b19ba7d5a4dc419925d93c5b98280861a5d2b3f16e4e4c99b93952ccd83a2d361764f1015a9873f0bb2e8de435931727e8b92aaa99280a048b880cfd6e83a2c30e7e244ab27480a064e9f5f82ba6737252aa9764f12e839339ba7c164b11bd5a1e4aba3d925dc5d96a3)
(k 9 14 0x10920e4555d0af58c359612f1356ccc4567ebf09d9ca0216e8f41c6d5d880a62ff28c8996e7faad5a1f450d0751a345ba0e2ddaecd0b5519317f9271dd1755ab5922862b64a83aec8fa2e4962a11e83aee4e8330c97a3e4a62e4952f8a8b51824ec950719280a064ea35fd2c3243e95ac15185ba2cc328e7e2dc284fa8ba8ccb578c30cb61a5c19ab741897a6e26618c365abc1f5065f9966a95a3359232cbf4fa8e1235c5ba0c9cc4c80892c057e1924e602b54952a2d4bf4fa8e4e20e56ac44b93957b0c9c95aa31ae4acd72b6b230446b2d02305feab18251883658cb13ea356ad41cd5a30495a2a578e6ad4d846a26af65860c3423c734fab445536cd51b2667372569a8d532e5235ca32ee4a4ac6a88b20d8232494a0d47370c15d94713139458c94e5465dc1c25e5e3549cb066e1164946f324e6b12ec6686f86abe0e9b16a27c1ccfa1c61aaf2ed6204fa5d0a45d2b0d60b2e6617ec135441a26b713e27223e4a20e9a6d509172d5254aaec405068f9254e62610140993538392524b075fa8e4f05))))
(br 134
(br 69
(k 8 15 0xd50a8a73376091715e61a67373ddaa8318258976163338b9ee45c698c13567f3761a3c2c93e13982ccc4e5026aabcd3186f7418d348c41c1577071aa234b122e7b8669397ba84b19bb549cb04b7418d32546089cb0667052667e96eb110542a72106811d5a6f7478b14148ebdc284b191aec6088135542d383ae4247075d8159969faaf9bd76ae4dc589461fab12dd0659e46304325fab19bd742c4ee3048f4b8c19bb0e7e25ca31625ba0c8eb0dee0d58ca0a64a5c2c4c14b9ef2b1aa51850b55722568eb55622730532583370f79b858aee4620c6f2932382c1e669b22e25b4348e0e27cbb3f515698b73045db545b99315192fd9f84ba6f551aa7fa2ebb0a14b89760c74609fac9058a0eaa2aaff48d77079991d325eebf1327e9823057630dee264c917e64b0666d7)
(br 79
(k 8 12 0x18250cdc60927989432326e91c74465020b57bcdc65907398cb51cb6b21593ca5a50a643e8991f4f250a3b33146b591ac496a722324e5822c4fb33197171a6b540846666cb3064705162465052fcd3608fd2ec99b2c2bd965fa8e2e49c25d622558250cb523176519eebf4c8fd1424b97f3f2ce415198b9af3334c7e8d760bdd87351765f99a20ccb4e49dd255a41ccb196bb15ad33e8fd182bb11a55d5aa31275197657b2e2e19aaf273611565da845db042acfe4b8e60f2bf518cb247075dcc53234c23e76c135d6ac9)
(br 64
(k 8 14 0x30c5186aabca33dd86a10f761932ab18635572d326669c146085c95e25daa2329760ccd3644d27226f7136558ab5782996b511d52f3365865abc9fa6697618ab25c12ec36aa85a72b0fd57896c1cd53f5a62a294cdc2fc4f518a157c1e66105518a35fc1cfd20acb938b5264fd0b75189930d2ed59f9072dcaba4ecb1aa65a5c96a0a30632f71aa6096ed39584b861b555e27eb751a842bcf761cb47bc645cb4c32c50a8cd394ad4284b93066613f37a8483a4ecb5ac1672831a64e466a651751866a8d7e4fc66abc41cbf5184c9dd3741d5e25583334d9273dc2355e55ca4c9d47171622fcb122ec151894a648d57ccc57a66574977b860d264e9cad596c916a558658b160a5e661325aa2e7322e8325e839562320d45a93a71aaac597335785ab2cab30c5ac1465c65eed7)
(k 9 15 0x7eb0c2ac6ab0d4232cd51236ba65622c5faaf04d92e30cad3f51ab108383a865abb04bb5542d30d356866ab5922b4b53345ac16a23247e996bf988579135d9a6ad0cd4d9a64157707508fd26491992308d7324e6cb0731fe37a6d5a7ea5c8ca5a659fa48e0ebb58ccc5c882a3333588992e496a32ad19225ea2b51364e89b3090a324e6b1658af58c648c98b9cc9cc4c325fa20a58cd4c965ccd5620e65c7458b5d860979996aad04bb0daaa169bdc34cf720a95abcb51234155e5ab5c918cb8c96a69ab42664669aece2091aecd330a2e196bb35cad5aa3424f235a883c8d769915628cd356850d5320f5930cb4d35db56621a64b883a0d5ed51a65190725ca3106f704b9d5aad361ce44b9232b220e46990ea3dc160ebb5084ad873935cbb0de2be5621d76d51ae48d7699608ab16a619367f1078aa4eaf25c2ace63f891a57334bab48aa4e41461cb5ee07325e532d48e66d72321945d05d8b9867f0ff17506559cc7f84b97e41d8460d266a3f507ac9865a50c93b2c1de670791aed6228cd322eab2ec266cb4b9a632d6a3dcd3559764e50717e992d45f9964b60f1751cc42fd46099969a7075da844b9767bac425c1f52eb53d817c7396a2ea34c89b34c0e7534fe5a196839ce2ea337b059295))))
(br 139
(br 64
(k 8 12 0x44cd71eebf1137ba3c4794323d7ec10e649cbf3dd0689adc43e8619aaf8f91e325aefd11623d6a5588f4b9374b48f25b07202d5509015f8bf6b87e9ab431aabf0a5458fd55b5e1ec310766927808d54d52910635cb50526a49e0a9f11910635a451a495090d72966b2466a4f015fa8c82a5a4652d51896a3282a5c4b4fd5754657b24d7998b3a26c94ac9a83eb24d7a8a030593847aac9712f190a612e8f41c148c855d5c993f42bcfb6196b25ee13e5594c2ae928c9cc9b9ae83125ac89735e6a59cd7a6b0c4b88641855c94ababb3539d0e1ecb)
(br 74
(k 9 20 0xbf15e8311a9725211e5c850c1d1f949aa8396898b561e2360abb0bf236522fc80a35aa2ec2fafc8d82a8c25ac13a9370d7296bb50ca5324dc8aa5aab1422853228557291295d9ae9b8959aeaf25c0d28335d1330d1e12e771fc835c95639aee5a26e83186bf35c2ed062bce6cb87ac420ea13065b052ed6447887ac5fa1ee8f44daa0e6f72564a5af33055d34d599c3d960f75fb55050e2988916aab482c05466f1ee878a19cd5a4cc1e61f431ee8f15f136a9012c46a91358a45fa4150f07387a5aad1624cb044191f44e5a87bf48fa260e657a3632878b9162915fb5576284c1106bb1aa4fa023559a1d43dcded548afd4628c96a1e9904ed0d574192d478bb6bb045d855afe1ed517e35e1efd618608af1ccbb589af2d0c12c6662c5ef1909f1bd822bcbb58c1420ca49cd62608d7a88bb1ce630f65cd411ec123e95b54cb15e4b8c1107075da865a354a3097999eecb15a25a836a996bb8c860a3c65ae60a0c15c9aa8335c545724c5aacb8792d0731bd96911aaa11aa56a4e7ec0556a512d479828388f11e970b17b8b52b52e7312d398418e72d47aed961c4a12445f8bf6699424496cc44c65ac1659cc509221bc3999675608b5469010de14ceac156a3d4643c2665a93a1e49c50cb54725089a5ca322a7356823d61494de9196b2d56c9)
(k 9 16 0xa3146b10b1475464c51d9985da3c50aac28e3f1d0af1ccb923c5f9f4d7a4ac65a16283186bf17258b2e1e41c4b4dac1172cb0b5478cb3053a5c92e0b5907956982478bf35d437e847afd760a7330af58a0a83659194dc96a3282b2c27522bf51860a149d05f9c53a5c9427519621eb97ea345f9429961cd421e3060acb4e8a34784192ec12ec4bb2d72a504fe6e2457ea32ed1e24a65c74fd2d4cd1064ed273345f518e6ad55b246a8f728c5293ac11627bb5506162a32ec368d59a94ac3479151772d838508d52dcfda1a0c4ce0a4552d50c1c354f213b2d13b19589ee2931d12e9d82a3d7243cf70bf3302ec3e865da0c3f5158e935808fd4a48f6491d326661d4d5324a1ade7e7ba8c7e89d1d48d264b1a48a1368b9284b10ca4790150a645091a4cb566ac35f82961eb714b3257e66bf425e99132c15a899235423f4a19a882a5f0f52b0c2fe5225a992dcfd55aedae8b)))
(br 79
(k 9 19 0x9d1058396a5898265a042bc67ab9ae939eeab24e829eed325a9195919681464839ef2358865c8c0faaf65a060a34c4b9a757105699972705f2ad5af764d149f892a129b7b85308645a3c4c91e569822c47bb04a69b20a58b2e660f755ab4c141c8f0af58b2d0621f2f142cd0a547959295830561897a3cc111e1928f7ba5ead69cdc2b4c14d99632e4625c30516879564bccc7b92f2329883ac483c146091ef74185d8cb4bc1586b90d7408bf34d1e26d724cc5185d9b4cd1565fa760b270cd559725d93a414bf2ed830f0a15886bac55623c51a057ef71921ee8f5097ed30c1878ad578ad284bf7b8bf5d8c92fd4617e5694a64a3da6619287334c5fa8c5f85694a9b34ca31a68f9b9ae26c28e6e69a3cd7ab87328cd397b044183255b374d8325a7374785dae49d1a7375f93723cab6bc9428c87a469b34e6e334b92c4c95f8ab6bbf425d4a2c5055597228c9717f0f1052fd3a1fc52a0a975cc9cbb29b2e1226e7ba3c878c19b9ee9b1fa4ba6e7bafc266bf7e982d745850cdc2759646943231374d89d65c3c5795a5db245d90243c38a8d3abf1574b63e4266e28c494fd28a4696ac449546244ce6bafc6b97ecd938a113665ac450e6250b349ba86bf8785091f370a192afc7eb5deeab0875fb4d3223c5cb2c5c93ac113a3049d5c8cb3041c53a2ed7250976b22e47275043cbf38ae5fa4cd0f12eb965a34698c14e8cb12e698f250b066e12ec15ca943dcd31570f98a0212b2d609429921e699461fb234dc8fcb45c8c19b9970fac86bc8d372849726e25d970f34e5e25ca343cd35f89ba8451afd9a26cbf232d77ba058735)
(k 8 15 0xb12e4b541bdc5c847a6ec92a27bca56a971054a4fa6babc304b17b95e1730f106f7928b91326aac48393225d4ac1458c10beb913c60a2c354c141abc5687b1bd826aa5e669b1ee32d5e3dc879ee57b2d6a2ae87a4eaf086f7928af12e33ab43256a35cde2bd6298b2c2c4a14c4ded59990f3dc8f35c99a1e20c8f7bb5516ab05ace483cce0a49c3264e839075c8cb41dfe6aa0c2e9927f9aa9702c4ce99569276aaae5a2e465bfc41b561e32c5c9ab571397fa52d741e46bb20e32c50b5483c56ae0ff608ff839576acb5761ab371aa979f81aaa1304b147cdcd720b072ec2866e106a183abc6aa5e6622c5c9aa65a5c42b5e1ec30c35292f4c847a95822bcbb8388b2acaf20e3b92ec36a88f14ac106b20252a3ca1a68bb11e9796b5572099478996aaec3b90147aad5ad3))))))))
(br 127
(br 101
(br 104
(k 7 11 0x1431fa485398e8fd58c8c5ba86b526a95c1444d7e82846cd4b70b146bf646bb0b1475235585dca51d1068eac56a2351d2c4bb5f82555f23101474e657d0e0b2711358895ca56a26b172872b82bdc26b319184ac8c4e96a46c4e72091cc56245d2344d1b35475fa4c4215519ec14f909d26c8b588c32354a13a675593957cd44189ca34915584dc14b1578b5235052c4fe2fc4e932b139905132bf45c76870f)
(br 124
(k 7 11 0x5dafc2be6e0595195e8d2de96b516e2af37a1c548aa2e18280c568622f4b57883a2c46ad51716b2b5dcb445a2e45c9329a25672c39584696b39898589e40ef2d588f2731622c4e717162c30b13396e254b13fad452d6a12a1e5865558a2e870f)
(br 134
(k 9 14 0xc91632d2273911a4cc8428f398993110b4991846962b507398a66870f0c92328315e49c3e2e2d52d43cc98989d2145361e992d656f7099324b15a85fab4b5182c922e325052c56b433990735c4692d64c5c234d5568713059327519271174ad628312146ab48296275578c9192b530c6490620e0b170ea64c4c8b9515acac45d924a4c95acedee1aa58a14546569da864f1625a9867f162272d590abc2d45acc48bac686738793b48c9ac3c4c9615451a58ad44b551265aa4c5514689695e8358c5d769516a8b84189964abb2d107212573957882ad44c9d428d624c8b15aa0c264e65788d2869dad546c9939054644662e9da0c8c9322334d5acacd714615651c9cb74c9295ab25ee22e4b5874344c58987230b530e87192864994e5a92b61d44265ab212562d686355358989ad0d2b61ce61e8122a9c9ae64917a18b14748ab26462c7374ac7ea423262b23578b14ac588abac52a4d533235d858afc83162c916a64cec9b9072b7b8d558c6aac645cd761cac9a9fb2315e1dcf75a89d262995b931525510f35d58d0e1e8b)
(k 9 14 0x4648caed2705c9628b8cbdca18d5a8830d83059ca321165da6458ad4a707f6bb0e630f12d9492382a6a6a89ca6b0f6188d2b4bb358bb4d430e1ed59890f187056b815737a35766bc650f23a82a3287cac294b247539131abc3cbb9a8aaa03572ee332345c846b94b969fa11a358fb2d3f55e19220305a19cc4f686246356873d80a8e4e16b4349d35193292926482bd1a6ad46572d11e29b2909d61cd687191261265188d2c507274d687057b8ab24c3f6927d29ad7171808a5d363210639d5d5d9ad0e1e46482d0c498a8d0ce70f143418c1498b52c48324c2c69661aac8643cc90835895b4339bdc35887d44fa21e73a1abc469aa1ef1926247a87272a298a35923f48d6ba8c479214c52b414469aa58a5719418931ae8323e96878648308e23ed851a672420c28d3566235d628391aed2a50c454fd64c8c1065fcb6a64646a963353f646bb11a4a551246b135d6e8c88ea53438a84c88d52aec2ed1a5b964d79085d9af192fc51b25fb4b1929590523264afe862575330c4066a2d4c994d0e96f70b5235864d4fd918474d5ae90a9d1324aabc3f586262f71e5aa46a948ca628ea6ab1a1c3d1717))))
(br 105
(k 9 15 0x5aab44c89b2ed8647e0ac1272569234cd7682c1c47d76136bf23e83aed3212ea11ac25e029ca6c2be0ebb61b544d882a3abf608b926c5c93216e594e9425dafdaa2d499274619824cd769b1aab92725d9aa177238ea860e8b09cc4d6e5f83dc4d5a5d82057264bf45c9925dc1c94a3a2ac9b64ab40ad34a6cab8e8ad1369564b0426d7225c9b568615db56661ec56a350547455b256a44c8e976c11825cbf44e4bb5c93925d42d51393d9394753648d7707618c13548e90620daab911d6a8d5325829b11d609fa2e4a16aafc20b392ee670745c345b91d609aa4741f6aa2d4c31f696a32dc27586d58991d10620c53579165dccc2d6965da67138384754613a3ece626c12262ee67074d8486768993b5ab0416b4b90a4f07226d55fbe41466089b6accc2029b609aa2029b51b0e3e0b945864c552941456c8537338381f546839aa1a49155ccc28cd60cea3558753f5070428fe3ea963ac114ad54db0e26c7)
(br 97
(k 9 16 0x4dca735c9b48c2ed2a2d5f212e9b0d65d88d5588d4da858f1329a89834557134ac7ca0a414b1344f943e3a710979590f41516d7a186bcb47b89cc4e5a91a842e4d129e462e65aab063cb6029092303da5d2a63c4e73051424e54e55d436bc3e6a35c1acab63c4c2053950e969f840d361f2b8c8f71467ba8423b136387c962976b84aa5d772d11d4ad4a58c641eed12669a4b50d9a84ba2c22d4ad18ec8c0fac78991d7b92a254f7a6aae31c639f2792549abdc4a916b1a1c3c4a8a1a161a43cd74e863a749ca86858e92d4844a98f3936842c74bb484214958692b44d8f3999c1536c108b4ae0a256af2462fc3365258a0a8335e668b1334ae0ac7226536564ad3382a46bb469231aebf41435e66a3246bb20ac74dc1c518c73dc1464d5ef018b9f22729aa858f4b358c7107214750f10151a1a7cc4cf620c41d0d0724241d42b90a128e6a8c850c5c9ac8666bf459075d88d20a8ca5cc70c7254f70f1165d88cc848b43d2eb907123252ccd9a98d2e52c4092acd12b39579393346b6389c99a8d25a9ca1f350c79ca9666c6516a195895a668b14ea324252e560eb0d47666972468991386bdc8c8a182b1c4ad2e4cd238391963aed36d5083136bb35e1a35d2d2c4aa9af0d1318eb457e45c9b04cc75a2d78785dcb51925a4d61f0d26a1829b96b1c2731d87b46261770d23a879761765594e8d9cb4646fd)
(br 93
(k 9 14 0x21e64a548b9a3050f935d9a22cd182adc86a0a16e6bc3cf9415264643356e344956bc3ea73912626d194148bc3d06d50d18284ad7c4ac9c2fd2d6a08b2556a8bcb48b9a34b0955a90568c9d07071363548bbf57e21afd8383552ebf35c35cb16091f2fdaa20dfa6716a4d5ae8ba8c7e9275aa2f074a8bf26c5fbf41fb3d46a524e5218ea0a58adc939fb0768c8c31e3e47936234d13e48b6b86884c962959aafc508b15fb5c8f90d4d4a5474b13e5ae9b6091f23c8fa4682a6c86a2e45afdaa12d2352ad723e5f88d6bc348f9ae544994757e475174c562d17e9174844a4f9534d596a0a830589ab2d12b058ba422c61abf18e4b523416420d545afd232a305869f29b21a959f2415a263c9c4a4d51294aac57e648b1162bf3261a68bf60f330a1324b59ca0e4cc8cc5c3e8c9285325ace4969234b5198bbf45a9f295860cb4fd8bc1d2a266a32dcd52a296bf41432d8b896a6e67076384761eb711b0708d9a88d8ebf5a313)
(k 9 14 0xb7304fd183211fa60c34609fad10a7908b717e53bf61a091284814069a4acd794adc48bf62e3f5a28d2663f4a11faa72fd1617f574e493d0c49e9a292af22e8623672b73f5a31d22e2048b6087729c2b48fa877194c5c33b45fab115e162f72bd3299887bdc304fd87a9c25e86325fa2bdaa21ef72bc4e60a8e9929760cce1a0af64ccc324a16096ea1c3df221464ab48e879285f28291d64b04d51fa6aa0ea76390f3dc4b8f915f1d5090f3dd1b3910f7c852ce63a82b049a8a49e44b98e8d8ebf5a21a263d2c0eef94c8525518eb05a30f058c5d2e6384752f1731d8333082a6a50e3b0f1354cbde1a4cc29d825bc3df23e51d11d87adda2182a723a5bb458f391ee998a59eeb13251d8b8a763887cd450e964cea29cc75a2fd5585ad2c5a89b64ccc9c8a9ce5921214a5395ad2c64ccdf23dc7eb262e812526a9f21323d92ec11f2b59c9051eed53e6024e4f91571764a549c91725a3eab4d64d464ce46496d4e272568fd4e54f1925a308de53b2676474d5414c9192a74d93355b1d4713)))))
(br 123
(br 105
(k 9 13 0xd516e20e82a6c4d9adaab909d6aafc518b98382757f0f41daaa117e15b079484dc1e0a17f0f41c4d89cc8cd650c4daa24aab0b92d60f2917260c140de9b1ac8f252a15cb56569511e2468eb053641410150b55164dc8d7e15ab50d54d90547b06569f1291334d91f1d9b8ad3552543d0904da3d73059584dab45cc142e4ad95ca495c760e1466aa6c4d8d6ad11a6aa3c41d1a6a986a11362b49b4787d146c31369d8ab9ac95431d89b1c50895a6d7226d5a10a5a8a15b8b96acac424b53b98e4ac63ccdaaad326522fc6a89d60ae4898ee24c639bc44d82c9998932569f5aab46a88ba7893326665a91361a863a1729b182bf0b7116d51265ab05732b82c34426564ac4ea5b392572589849499326930713297a4a83cac4c96a244639569aa864b138e92f24b072022d60e0faa51169d5bcae0a3f44a87eaae02476269912b83ad45c96e839292ad5a44d017ec244ad4a4c8d256d2b978ab4f9354c48092250aacb98ec9646b3)
(br 101
(br 139
(k 9 13 0x4a4ad4051d2028ead415e8d4d60215340cf423d6335848ab8e91350c588b348bf652c9064c4c6acae4e2570d468c91928134420d626acac2bc91a592f135b88d30cd52c446962ad4742cd2244d0d58b25fb2d1aa434fd0793f61a939d8a8c342d668d461a8d1491aa58d461afd99925484b112f4c59230e6a15e830c9aea2c55e6a989cd630d09aa428d3989d2dc80a42af418b716ea52fc529942be02909e4a590a8d4589ac05314852ed5a1c3c468c99e88516a2356351868b3434b749e5625f613445195d4e91ab1193510815a94a102b515eb946c04468aec3d3b21a1c142045f21ac325228c9d2b4b1868b1479cefe2a68f1269392e54d5f0d16a5782fac44094aaf308489634d93ace5612e5a8c28f048b2696b38988d11ac91265197e1145295a5a9a4409228d1fa86a9ab141c9c2760a529922548f12a4ea0c4d44e94b71419928b58d74a684695ac9a285894b4d5c8295fac92b6534b1022750d1b65e2451a2048d252a561a5e8719)
(k 9 13 0x143908ad2c61b0f0d116a64cae1225b213452b83825e5aad16a478fb2b17e5ab444b44c96aad558b51f592b3898ad1864ac81848b1162772a28199aaca1a4e4ad1ab5266226999dcb3569af2d12b16ad72b667192c212f275a8b114d93ad4ad8483b9173116a81116b199b261b2921e192545212c51a43d3624e333325613a58c66668b868b5325191326496b1359c74878b13548789d59ad459b0c0b2a52e49d3561e8b90849d9210b2187ad487b0e1a0ca2c4e64852d5ca1b0f6888b11d4596432464a549e2e442ad4908c98cb04389363990ab13b88ea72b921e8ead4c906f8ea1e64ac5170d21a87b4666164d716211637ae4c12c66646449d3a4b927215ac348c91958886c65820b549c344596b43126d790a5426c7d50d0226d435c91e10646ae4b52c61ad1055a748b10ab590a0224a9d22c849493ea156268ace5705))
(br 97
(k 8 13 0x11d143156a16ac14948d122e0b0710d1ab17a391787858bf63abf1564363ad710d41c4c946d794863a1a274a543643390c760c3e0a1ab2131c97c363a9b202355399481ac52daaab508a34db1c7ea0eb38ec4c838599fa83a2c9b2acd5878b38e84db05076b90126a6a9fabf20e7eacc469fad1328d723214a73204d59a8b37ed6c6a850880a85aabf2ce6a8c81a29d58afc3c84ea657eb37ea2c26ad53f57e6b8fd59aac559aa23a8092aa323a4eb049ca3a80b564207545a6566304a368a6eaf23)
(k 9 15 0x212a12129b182425ab211822bdaa45d5a8c9254d96f2b101263096a9fa2864a07345a12d5908929aa8c9fb570e613e9193a8c408fd469aab78bafc92b5c264252559fd92ad2de2e968b52ac6485b589258ea52ad045a0d628ea52b78c8ad2de1e52c589a283162ab136484d14964f0712718e4ec95390b63d936855088529442ac5064e52555ade0a3245196e7ea045bae45696e0e6fd4c89912d8b9a2b3adcb74b1398c8c921d6e1628307358afc39902588be80b25fa8b0ad9a89d8c9055bcac849a24c81d4812c53a15ab194c950116eb950824a9d58adc995fa6c26a8cc955a405090512463a58c949e93e46563177e808a913f62e84d4c4ca4b1d5baae46b3192122d135646272a18e9172526a992951239cb444766e4e592c79d8f63f46a9462644cb5525948fd11e23ca39a9fad58ba544ca3a7e896a733519a9c96c956ac34359393361a474589198ec948b8519bc6694e6ad550b1d562c4d516e2e51a58b44356564e61a1a42326156a128d3558e1432508d5bce5a329050c958f1d4d824448cb5fac90c97e956b10d2558ad0fda9a64a39a8fd28cab648671fa5b28d632309b5692b3260e464ad2332b0b7488f62de562c55b4b92868c8cab0b74cb26732902dd56999c89908fa5c5dfa14b5f89955a448c97e55ac4639562ae6aa192c756713))))
(br 131
(br 105
(br 124
(k 8 13 0x12664ad7272bc285824e56a8b1395793960a6c25542bb24e9c9395089389d9ca84b33d8850c999ce5360b7235432935577130c92ed4259a262bcbb13a4056abf0c948a02b32a62ecb53542eb1e9a23cc73565a4e5474ea864a17e59a6422d026386122daaa11372ee5ab50b3a3a7642116c713ab349424c8f275420f69d59ad63b4b08111e931026aabc499061fcaf35adc24e521869586aed424250f1024788f0baa120a7d4e93386ce489a421ac9ea9aa2a3c515830d82c9d4e4342156e40a8499132b51255b90a4ca74929274e86f242814cb55672b)
(k 9 15 0x1aa3564b2308f608d52e60305142b4a0a2862b2915a9692b13630d77236a9392b45acac4ce5a2d4c328646bb9484e5725da6c6b2562e4af2d4a7a58c34cd771f8292d2961727304ccb48d4daee46d50b92c86193b39509331372313348d1aa15dca45c93a294d70513614a4e9ab4b5397204f5ca349d294d550c75172125253e3a21230a6e5e04ca74b93565f1da584dce50923a6ad2c8e9aabb9192d272569235dca4a585a9ed3b050a5a2d3a4a5331d24e28e9948d7629c5da6480a2c4ec1456cbd1da5b5642172a5324a2aa7051731d0ad8aa4a2b6132912542696212a509b91a65764164ed595acca484dab6429588b2729b27256c842b4c94e537131219c85d1428d13346ab62b2b948ada6c2456614a8b90898d264b4b24e90a4a61cae3a24a4965a13a8ea9e434b12590a4e4945c93a52b0e732b18252a7230521538c1273215ccce0ac7139136ad1266aaec5a95a4a8bb50b2430e4210b3d848ad3549b9aa9599cae524863a15353b0430e732116a5d849ce4bb9084da5f3960cce0a2b52b1aa8e8b91aaa12c8ea8b1921930939861c3d334250a9b0ea2e51a1365ca35422b4c3186d54aaee470d))
(br 93
(k 9 15 0x43499c8425562d1121998a51068d48626a126644c84cad662132b6385093358a0e1ac9096cce420c635d17338682eac44b66689a35a2bf16a16a7f898c94b6563250f63863a1ec314b5cad6422770f8682358f1311346c3c89afc4996eb568c741872b242518ac974ad58ccc2e95b13469137e9135b81cd626accd1304cb5c7399bf57e12da6a3431e5a848b7172bfacac4969fa44d8f1d25a1432d63b244843fcb52ad5a5c5c4aa520ae838698e286499fc568ba49a3443656b7096c9c8d2de8b4b5a84351a4dcb49494b90a4f135f93325a1072b84a670d09b99b1d921872b08746a86599273b0b1a6951a3ccc286669db1c30d2a2455a24d32d587be4494638b918f4b6888f1aab78bcb468c9e26254d116e8f1070d0d15bb1cd50d11aa3551ac3af8c7356972118e6a8b94356a2dca2a4da32712d6394d869ab0f9590d3e486ca4545625085cc8451b442be1a4797220d8ea12e8d118ea1498c752a345c9aa9498e545f2182b919ad531e4211e6a992b1172a127290b061a9b99c14588958b89b2b4952cd059084c5094851ab1415a22c52b08d039a45662352ab17ec5c2d54a2cd3261866a2c56a556232c9b2842c8c3a19429546c84284b54b56225a2dd169911341a848484c9944192a7396a8d1ad1948b14ac09594a35fb17136136c314ab5a18b55988b30d422d4c322c1c517432851b2113e46b457221e84cac2544f92abf7ec5c4d90626c9f136995f89930c26d329f0b9a1a2d1b216a868a344db0c68adeb1354235a2b7c8426d8668c3c459a2116b13565a848d187adc20c50b44c621275354849424aac499598999a3574fc9c4c559588993544293622d324aac57e4c4d1098a2eae28cad1c55b2669527ac51a11ab164bf61b23)
(br 101
(k 9 14 0x4e51521a25442a728d90c8c2351d416428b80fe39a763a8d6884a91a56afcb516a81325f217e20593177ed2c3262a8991d08d4096ef9096a062e25a817cb245462e7c96668a4305a5835e4268d2cfd91abc7ca524360a4167222c8ba42afa5891a0b210af64a4632451a153982c3460992f94d9310a36488535529326470d17e6b993177eccc22e428292115582b442c51a328e625b513e85896a56d4662f99b9054745b9fab35c94b2a25bc844696ef96a89cbe49ea7305126345664583f5624aacce73b1f282ccc3f50b2386c3c2a6814060a4a46ba526ac8c6bc148286aa650929e469f9090913a4c94e4a9cca320b2b0c9948a710664abc20d024f992a382ccc4f8a7266950c984a7d5e264c91ae425928120a648c984a7d47238691d21a6a9e443d0153c14948994261ac919248e524ae0a8e882a4c94a0486b24feb559931434fd21a57d3411b2320d6a28c9d13a915fca42c51a12351a34a5a4d6a2dd235fc7424c9f4ae5a27ca386c15a327)
(k 9 18 0xad84be4414c920a64d2c669214ec3df2af046a673794a3a7c884be61e4253314b92c7492be592272a5c9460aa33382b1c1934b0c9a5a062e4149bb252709e3192149464c26a62126b8bd2df24151d4e53b1f28089d8ed2da24a456be44da2b1d08d94846b463b2d096c5e9622a9ca66610a166c246f1faa79d9254cc7cc2536c90a73464e4dc158ea309b64a0a9387ca3b3b8792d2a29391796c1413ab590a4ef912d3f49b6392545cd10f6b53fc769613a5c9ab4b23a28a9ca96b78288bcb50964b1c5a90d648c98e8af0feb529ad10d59ec960b2713d334849a29d06690b3d849a30d212d57c89d2dcb513a5c98e49dab2521ad182c3e5616b4b1aa8b05553a5290d68a2e1eb712b8790f84a6c579313461efd099579aa2d5090a75854984c344a546d19dc9e46b3033646a15798e116bf13945a570599857cac95a2e1e31c8798e7b022aa14b450d56425fa0cd7948bf35e2e243554e50f8292d4e6468b20a48d054549ba46cd5788b4b505639230c722e730587cad1a43c2fd0d10f42a72d145c8dfa21b293e494afd2319a29673050854e97286a3a30485828857cc3c55e4648d05869f2a3129474f99b86099af98789099a9ccac544c14e5264e54b3382b1d36c3))))
(br 135
(br 105
(k 9 14 0x2fc1cd8ea714e27ca526612b312131eb64850d5f9668b06396e8b5992122c339160cec73ece498a154f2b23e29c494ee53a565618256a9d35909132742d489c9556ad157a9bf44ac9d4ccbc4854a2ad92b7598ad14953b044c55a2ae2928b97a9d82116a75bb261a15e5bcac3bc4c8980cea19ccad2a2049522e42a70a72dd16bf0bf1321cc8b53a5662116a117e990ce928a153a560216e8b29c459330990acdab2321a6a856d8e14260d6e1aa729286ace5e2dc5094ad52644d98e6aa9d37908d527c5b8a1265aab316e285aa4cd830d5f8adadc24aa12456eb31564db1e271d2565f895c354e1569125ea524a9d5991f484538955ccac4e53a0c34ece53647d4ec7133a889b2260a2408d3794ce56a79cc358223e952fc8682728560c35564843e85ad3342b061b3995a9c4952a4853ab36ac142049d5f89d59893a9c53a5f135b83bcac31cab9cc4c9ca5e9b0ab31c9a85d9ca754213a63cbcfa1350e33982cac214951f6d713126458854dcbe1aa726e4e85a93553cee1abf6092b187130ab898a696f270a11f5336087d2149d61ce656a712b44d4e4ad134e897c4d32b313253a1289afdaaf9)
(k 9 13 0x43458b4448426686b14aab48691d415a2b70ab5682754ef94156e12aad11653ade1a26c4da1a242694749aa86b155ab44da1a334529926947556b791acc918a1c8ca1be55a12ad17e866be56e3043e50549adc6088d7eccc234995bc8e1abb0bb2ac9b9189d176a19a88b17e50cd445a349b979353e422e2e7ca044593620b3925e569d20a2d69a4acb12d65f0d60917055a763ad17eb0c25f214ed668b858c850516250e0a1332113ab18eacc4293a3c922588c3234b1408c32c52b171174a8a1a148d58858ccc4cd0d5af955822e5e8ec8420d5e12253ac4e62c4af4a846abca1adcc345c5c4cd2a5b95e4d4af60841abc619fc30c99a19cd62117a19cd5af99b935324b10f24a962f90c19ea422d440accc39cc1445a2e45c53a2d26255212c5673b1f21e65e5444d582a8be52a22e732ec4d91739a044d9767758ccc574ee4b935ab8792042ed3240b04424fe428f2b1a6c8e1acb))
(k 0 0 0x0))))))))
(br 127
(br 97
(br 126
(br 148
(k 9 15 0xaf83c8c1d4a5459765794e1733f4bc6435e5a17ed78d8a12ee464750746523062c6d4ec9236d79f89723457a7ea5a845099a29d62c91ae28433a9cd78d9762c55e16f4b4bc6656a915e2bd42297194b82552ea134d4715e52d2f2b3a85ba2caf16299858a748ba5a5c4ab4cf7418a108f29c974aa3425ca791a645b9238388b4bac57625d19266bf0814eb4dae3dc8d1ee519321ae6594ea346a047b92e22cd31a6973dcbe2dccd3dd064fcadccc66cad4ea103fcfc8b3e899a969fd94a5a6641ca79fd851ab164c34579ee29cbf177071465fb5e661ae1428d2054e2051ec929e58a0ebf8d899a962554b55a9423e96979585185f08b589ee8350835906a9106ada2d7e2344c8a146aa4a691a81538af28c8b65b24172b1255061429553aee47170a12565650cb90da8ea3686a3e46e0ea1142d7968a4b5c29d6212a5899a8319a5da34f609541ac4cd4b92f14eb12554b2b8c8529e4a1a8c5489b52b5c5899a5287146a36a72969f89b29e3612eb133656a16484aa37071421d52a5cc7c4a89552b5da6c723a5d895698a126ca5a9d9214ebb14ec99186706f2acf62c4955285391eb14bc6453c8c2c5362641528d3d94b4c9ad4ec9959310a79191f4bb257e28e6748c2c48f33aac98afc588bf4694ac9658a1294294a925ca1a5a8c53852d2d46c90f24ab4c2562a4351f4bafdaf03)
(br 160
(k 9 14 0x50c7bc74658a714ea14c8a155c8c12f3f43e5e10a9aa859a15f070bb509561d4ab4bc4c5d95e0a76acfd2f190ab5384ca15af0f4acac1928792a55a6c4ab5e162c44a88328c6425536255ae53c3c5899a4aaae56304649a6a529c7b94e96a6a4fd5b34d3520e4ba965dcb4a59764ba0f2b3aa846094e4a8a199cc14ad42ab89b1c4790223d2a156792c4b3a5536133492557e4ac5197f491338aa55ae4ac8c8bf8ea4619a8d32433a86574d17e2fe2a26c9ecae1e53d2b91a6411ab133656ab538ab0952c6630f1922dca78783051e6755cac22c9d5b94e1dca755c8d962840cea7358fa4d54211e2c847a2c6750caed2a51624c833d1c99926972dd422654f3f03baae5634cab2866a156a799b0497855a3cbf06755a9e671589c0c9f98214f3d0f24aa346594eb19893943c4b98255cae2614f4b206bf27b334bc50e1e978752ae66b18a8b72eca711a20cbf0ee97589d41dca725d621dca72269746aac41d761dd074a845afc45adc9717ef741d0612e57ce50f12ebb898bb41cbf1422ed0f40d1a6753a664635ca712e539562ac5b92e3b9d5421dd3212e992ad1b1304bc4d422bc8b40c774c85ba2c559cc99a470325d1abf0ce63a0e4b90f11681afcfa4fd0725c91a0e4ba64399964b8a725e46ab46ac63ad10d732e062accb0f755c74bb898649ee970c7509074aaee5a3dcbf09f5597f4304bd6e3a2059229c8f5dc4c4a94613f3d28d4a60b5c22d7e2c4975dc1e6629c205926b0c95fa2c5fa8689aac41d061b446b449553aec102a3648a787b2e46296bb1424189514ec155b1c2bd92305573309535d4a1769560c3c53ae614f0f2b7331da5e5717)
(br 140
(k 8 12 0x772dc4da5cea31c97235572b095d96be1632b48d561139fcb44b8b152cac14ea9152a19cc8ee2c9206408cd2dc975498e23e7723eb731d2f319313045499c8195e2bd52609dc98a4660adc81a56973ab54097142f7b8c4c898a758cad520a729626632262874b95aad8e0a14b983132c412f132c6a33f23e4fe2739162539973181c7447d4313f64c8e1a1428335c4d93153853a95af1b638a891f5092b390cb2554b3181863a948111a3059229cb94b94254cbc2bcee538a1638631d52e1dc57976a72969714255b1d4a950c950b36574d0970977bb24bb96831e9654562a50b12557631c8ba5b048788fa5a5e5717)
(br 152
(k 9 14 0xc740d1b20635e36d305bb2ca781c8c8184194e790634fa56570f0d34ac69c0e3e1036bb4cbf8d8832367ba7c9eaed0d13e5d9365f8bb53c0c29e072b91826c8b5fc0c35ca73c92b2b87a6415b4cb5e360996bc6da61768d0d22ed4a2ed62ab0ee2fd2e7b9d4509063dd361ee9f5f91b53a664614e6519618d4e7906725cd73dd0653a843dd5619653d7c68aacd28d11e31d065f8f7658a71ee2a4cecb20d56b10f74d91e5f91b2bea5cad4e2544ac6dae9987cd443495a55426990d5f92b9188f256a712acb21abf87b54878a940d7e2acd3284548a914a3ab1d42f71a254868a067550afee21a2ab1532f152f7065a75a223552bf28850cd429c87b5dee236105ee655faa45091e4d9ae52d0f5385f12e6b9c4a793ea75fc0c538a743cd3978772064ba357ed14c8cb31c7b94e2ad96197035faa45f8cb4e84bd2d0314e65c3d2346b45631d)
(br 156
(k 9 14 0x21e919328e8a72648fa46a9649c48e9038f91f2e452b5e962e6aa2266bc755514a5c92a8d8788d918831c4528975493231d5713254878773dd56cb0d31134acc697b8a9a55ae65a18e71153130e2a30a33dd52d7246cb13246a9d928111f4ae160ab16d59e7f7163c740cea56384fd4bb89d4994bcd62629f1d12e56e6a256071f03adc4b4c0e3a2949706752b1e6b1369847d0c7b92ad714d538d5099539af4d4a8a766cacb8971528a50ea4ca5e6a05f4b849dc51e18d4f03045976e255b1e3b13878af14f0f2564b62612db89571319a89cad02c725e5c6270327e47d13818cd20f1395aa412f2bb8857caca329643d4b53cbe9b0d6491309f8fa2653cd42665e29d9a44c4b94ecd54883abc57a9c974acac25e3e53c0e46a123e25eb3c1c6994246c7e4644c4bc3c226ab4091f12f134cc8e6a43c2663f2314227ea12361e12ea12ac9991c4e3ad1)
(k 9 13 0x4b445c25e2ea996b242a69a475134b91335da60f7549134bcb61e4b419644d8aa996dc5928111e83a264d9ae5588109ba18fa478796ba944d9ae99878a53549b25a4be3a2566ad76983ea9c9b14b4be3a25d4b32c9b96a9592c1089b4c60c3e6a09997b4c43d4b97afe3ad10d58f8972c65640d4b34d0f28687d3489a3ead91f0c960c4e06226a5a049f92e8d12eb168ccc8988d0eea52869658cae3a11e8f9ae688755091758a5c8d8b9284ada5c50a945cb063e2846885d9d542970c750a94284ea5db0626d308d6597e868a522eb10978bae453a2e20495b452e8d478c1295ae35d4f0a7529822e52f2b0a73397e31c973a867305571350c3e6a18f071ae65b04638479af171926bb1d4a32452992d760d2c31d4614ac7898c75886bb05074aaec1af0b14f9ac4d8e1629529b4b95935868a594b648509b4955dc4c58a972b8ba5e5b51))))))
(br 106
(br 130
(k 9 15 0x48c4fc0c64cb412e9f46865a367da7d0314ec74e8c94a89725a13e892868fa5d079e9f66311d629f73f54d44448539b5325c883a351934d2a2e43166618b3314f0f95a7c5cc0cc728d0441ca71531d9f8475535b20f1b3ee2e27c9fc760647d2d2671d868c716f03256824ac4de3f038c89731c5ca27030f64ba5418c91c4e56818f70898d9f6214f6a79faa45b94e7b85b94e7328c8b3dd120ba8314ec92564d9f6754bc3672a12365045bce61e2ecaf25d2a29a91c3c9ec6c235454f88d4acce2e2858f01087ce56e8c87dd451925a50a2e2e1138e93ab7272b923e4e8da9b8184ea6c4b4ba4ea858e2726d2829ca748b98f2d4a83ed3e5dd444d899a7d4e4c8b913ea74282de26539944fa154234c368b29b4ace61ac109b2e66618a8d116b9958aa8c528487d3e36a716e2dc974d82a52f5b3b8952caa91b45098a9753cae7e4ac4ad2e5ba6c26692a295b4dd33aaafc4f8aadbd5e2756ecb13e2369faa84bcae7ea70952a54ebb9185b9dc3bae44b942a721a4352a28d3a29cb736a6d820a9316b6142629369faaa0333101556660de69c767f1b0b7669532b0a7469415caee0f21)
(br 139
(k 8 14 0xa308d5796e8311a11f4b649ac5792f2b46c234d62a50647aec22cbb4188b2ec5ba42a9242819769f4683de8647a2c83aed2eb906ba58c708f66c3e561463599a8d21a62952c9097236472112b66c3d764050f0f728e62c98da9c5196e2bcb74194e31cf713e2955f33112405f22bd4b4b358c70af35ccc66c3e5613591a9e36256a1a0c20d8f1311a27f374b55307089cb50f9a9038ca3d16a12424ac8d9ef014684795e953dc4a99a2554e7ba34286a54f85295cf7579e61e0a5a5abc29d471b0a74ac3d033dd92cb1ee286972027c9ae96286992e4648f947a0ea11f2a315b4eadd16242af43cf740d961cc8b116518a1ab7354f9e636bf19a20e965189f20d8e13eb95d8a8cb45366a96c645fcc61e060d25514f8ff2d14e3f9465fcc636fb)
(br 76
(k 8 13 0x21e8d5da9c4693950abc99a36878f717e7bc7429e56659f70f182234a12fe631b9aa7c13644d8b499691f44ec20fb3263687a9c8791d9fbde62a91963069217f1332e830314269a7a2071f14e274cd95c3d1b9a869a54a306d27636bf988bb34c3361ecb28427e3687afe5af911f12e2ed4e324bb81c8c7ba0e4bcb6c209752ee32d09757ce54228440d361469b9cb258214e9528cbf1465fcb45397f0f21ef798c34152b5a9d0629c5785da541ad76a927d4f234685dc8d2b2565db152e26c66cd4c5508a3234aba5e27e373512e5191b4fb157e25c7727c4fa849b077a5a064bafda721)
(br 58
(k 9 14 0x95c647b97f31262908a917e90a865b472068ca624c61a12e83a6e424c50d464464d325d3683c86cb2f0ee638da2fcd3839822e41dcc786a42a10a190aa4a21423dd733f0d39092196c1cc140c74578af14251a5e421fc9719240a8c4aabc699ee51939578772552ea1868509dc95a3c8ea6c17f214d91f3dcbf50c8c3dd214d97e970a15b91ec18190d4b5311a6469394acaf5092f211514c5ee26ca190c75521826b46d072432b3ec7ba3686a3a90a6d8e12d64a8c98a4296aa44ea1a514c12565aa17cd7c25c2553a66cfe325750d9884e5a620634d8f3950c4c07785cdd421724dd1350ce5a6f726281afe3a50d0718a50c4cfb0af15f0725d2b2b142254a1988bf3360f0d1523dc952731350b1c15e714a97e2bca32964bafd42f996897051aa5364a9075cb4c4e972bf2564dd1b04f5b9075792f2b3188ecae7e2a4c13e50789a86437121a2bc9f28d8a6088f8c78da1a1dc978ca8caf4a8954357221b2f095cb486a569757a5446df24de062031f3ed8ea32662172d7c9334de06bf508c9137509722853665a8c25a9750a549685132662f7335534d)
(br 49
(k 9 16 0x10d4c46297e2fda634c4fd4f0f0a541e7a86cdd432121a14f3f66c645baa25d8772dcc7b7863cc4f98f91332d1b7bcb4899038c8f740e3e464314b995a5cbf172d31079ea5a66a8643412862433747e06404a1c3c29696ada0e2643e5614f0f34e3607fa1c3c3358f1b7dcd429ccb8792e29c20cae31d4f1318e819ac9ba8c27f2d5049cd2e269bbdd424dd072065189754ae489a3e44dee4dcd6a16990d485035fc742a4c79687bc6e6214e4ea5a14e8966aa5030a766b1e321ee8343c44a0e2849560a62c98686997e50cc441a5a879a64b542a5142c141e424e499c353117e1579ea729d50c848dcb5f212b2b44c639f281c7c5398e47ccd81c6487887942f941e7a9684ba859b21a093323f3923e1f2af34cf789c0425e3ebb1334b89712ecd9ccac479964ad4f0f18e1768d33446c3cfb53c6e6a2e464b04879137ba66a10a1898a125d462848fd448d997317b8d325c34eb6a190aa44191b539334db1c4b92b509829fc0e3b5f12a1f22858f010bfa8c3495cb486bdc4f97664c0e3e34d2b137959373de1a26ca763ccc959965fc0e3a0af25e5663c7c95a6e1c4954de3f038c845cdca7296bf0fe5b9ee81b2c4b98e53bec578cd314bb4b96e304af202cd53cae1e136658b731e3e254cd53c644d89ca56cd53895a9e96c914f0f20ed304f9925da54cd538cd63bee374d)
(k 8 13 0x1725da5ca70e246abc255825088d284539429564c341772d19b192a2c938825e56879766909795b26624ad0729c53b2542a9196388a325583030fb60a0212a6923a80a948d6480f71f476661f69533636c9538a741c9520e7d9bc34d2aa521e255928d20ecd50b1c26ca7638a98190d40e7a27c32e064058ea53c91d31c65c0c64c35ee12eb908b87a84f90974dd43035f863a0627f1954a859a12eb913f4ba1e7b8eea713f4b8f73ba846587732c8f5288f25d421e44bc848ebdc64afd37031365385fadc40a9d3a1a72110b1b40c898579a681cf52d90a0542f917629e66818a18992d13f50ce49693f8ed45317b8a714e4ba859a20c9b106538f719d369714e8d106538672148d28a8389a8642a914b19b2b3ed06142698a52ed1b213dd36234f711b8c91acd53b1ebe51))))))
(br 96
(br 78
(k 9 15 0x6bc8455c648fa2e878c7206ab0f7aec5e321a6d729c28cfbaf9569b22eb9136b11a699908952429f45c6b92a4857243d3989b1e5b411ae4d92f53972508479d4992364cb5da6196f744c29ccb7b8c789da427d96a355cd424d8e43435d171722e26d6e45c5f32daf0327d6a2268b1ee58a6c0eac7899ef692e52e14247c4c6898e26cd740d7c31d4240cd123ec75c8f74bca36b9d499698972c431d36f709b63da465a8d571d1424d91e5886992e8d91d2873587806742b1d569b156a118e31a9e7313b484e626b7136b51216bb4ea60754acb435d3669c85f611d4e51ea11f6a7075509a6d751be44794e26cb71722e66680a3c2066f34ea640d46d7458a7282d71aeb11074789fa0751504d36b92e754a8a310a45a8407f69ce62622e0e7dae44286bc6cfea70b21fc86a14369eca243ca0b5c3892b5c85989ce435e730134a6d8e4ad1b2a28c9a6fb15646df6a708c9bcfb9ca064bae44291b3fb2d3f05)
(br 62
(k 9 15 0xc71d4909151f669c846b97719af8af31c9734cea133a1b5e2e35c6bb4d320ea1d469a65ae950ea2c5aec745e5b4123e40e328b84b9dc6592b17097899ae57d36c796913272254c75f45c4d96e9986b2440469b5e2a136b53ecd390864ccd0f22739868a5c2c63b4c80946b70ce2c46364a6c5190b57b2ca5a425b84da84fb246d3518c758b5e5af90a134d2644cb1478899ed2b2ed2e50c638a12d4ef2114e2052f133dc55e06b14d843c95a274b4dd6ea1a8451b4c53842c4caf29d421f2a11f2b5325363e48151d7cc623c52d2f45b5c506263dca36ba5c6890112f1363a84ea1af1b0d75a92e50d0d191924b8bb50ade2e0d185b5c68a6c6b8a724ca3296775b88199cbb146d74da845ba16971310b73bce61a226b781b2452dae8192f44da2d34cc7432ca7818a5236a763899689f2284fb4646bb4c57be4509a6991ae4794e34d0d45d193b8bb29df6c918e57976246c934c64c66062046b94f530bb96bee1f674a842cb734e0635d0f284475196bb4d8e3ec8e9aed368a94434d15090b7d84b96e6bb45a69904e54a9b29d8e2de0629c358eeb786b265e32c69a068bb5c197418198e34d031d103435424b9a69923e34e02284d38e8fb34daef95184654e4650b6b936972d440536232a528daed31964641ad02b753b25ef4d)
(br 134
(k 8 13 0x558ab285333523269919558ab1ee5da85331d0a7878a75dbe46bac435dee4d48793e41d7733a889b8fb9fa67074be4213ea72276f0c7539333ed3e930b94b96e4fd0e73051053690228c7b8f751b2cb1142f92a295a1e25cb79cc14b21ee4cc74f908526537054f847b2d923dca309ca0546c92c44d8519366944c1432d36996bad4698b5177354c962284a1a5635cbb9698ca1c5df235c4bd0750e5634df665a7c69aec879766bac426e7299829494c4afa0b3910b4ca0b2d1ee6392e25cc73dd47430fe8cc5d9295)
(br 142
(k 9 14 0x12eb109f0ce40cee8f55b2c82882b256e25c7ba7c50c9a4e48989b1c205678198e267377c9dd569b1360de9f31e0a26d2e13e63da44cd39339dd56a708b98ef7416e245c89b1c3894e89c0cda4bcf718f1314e89a666a44c9b10331cee1dd32b79089ac845a66a50e73137ca845098e40d1711e63a84ea25c23e2eab40ae4558ab415a20dac925c82b4c43d038ca16cb1015460ad1478ab2367f464b75389cc4ccb1ee3ca0a9f226409013cb1cd106b4142ad8ef7428630d64cb4c3b9197baad024d0689be0a1216bd24d11ae990c7ada2705698415a22c9dd566d4d863a4c8f1ee26ac73e62644c3ba6cb790a1445d3e5a54163877908d37c9e42ec7b1dd2e42cd34991335d161dc35d164fcdc34c972ad8e1dd6f1329d0a5d08b6b91e44c8f8588523d6e2433744da650c82d6d371770111e3dd3963c4d366d5088b1a68f10b1fcd325c3d6390b050cad2e631fc9b4f9e44b8ab285365b89745d21459050b29728483a3ed363a1418d174b91f2068f6985053981a2e908f5568110b11eb70c69b5088f3dd5622c9b23da66d5ca9446e0a2e4cb0a52653e9b0d34589927d36d79088b12e47d3e2a28ca051eb91518db5c47b2e2e4ad13089ce51eb912e8f85b9b6269b22ecb1314e4e265b5e0607741d373c90a9b22644da61e4a34da85f2b5)
(br 150
(k 9 15 0x69a7cf915e3191942d1ecb03c8f49cc158e27c908da40b1cf926a6c414c79a9f290882a7d21242f99b935117213e424cda3cb1e02485351b44587549b1e26a10972de2e4bc5d92f210b790a6b054f8358ee9322c44cda3ca0a9b13e9763ae432cc9196d78b8b94bd211425c937054f83c9350126e28e02a111ecb7cad41fcee8388da1e5d95c7741c83b4df232432632bb8b80c26352933011f61ad2b3ec95c2d427520ebb578a19f6f9324a09a6176a134e6a216a134df27526a11c23c1e162ed3669a64878733ba0f0526a3ee33174f89f324388f6bb11f3d9135d8f985a56750bb528d382ae45d883cad929b29a588a8aee0a216699d5f2fb4b8959f68ba94b111369869d05f6751a64e49f4dc143b8ea41536c96389b42c3ab4c5d92e28c6169cd429283b4cea43cc68bd042d536858bb9a85dc85a69910f458fe1fc634b9076988f137075d891a5c91aa24dbecd351be4398ee0d33ac547cc7d1b45d46c91763f92eb12365d86d24cbba8869a6b1b50ede2367f18e9b236a5b4c4d9a6bb8fc15ae95)
(k 8 13 0x35ccb2e4979192de0aa1068c14fe5ba9c27cc75387da5c8f9f6c75c92f4144ddae539a735508d32368aa84a0c15a2a52064f9f25c9ae116d765ad47d9051925ac568635c9723691a1ea19a8971f66ba84b5858a525687d048113e40439c5d4ec98c89f2ed0112e63bec8d91b5192622a8da8e02d769a541570b45c8bb26623dcd39a92f40495d042550391ce60a2e4fb13e6bb4c5c89b7cad44d9965384d9bcb534dae2069b2dcd31a6d73b8d37dc1642207311a6a08859a6a12d5324d5f211b3f8c769cc5929506ba64c98d8fb8791b1430f326032f06594ec998bdc8f826c774a91fa8ccc309770f80895ccc4ad6f0345c95c3e8229c4db1cd72dd23095284c735cb795a9f1b9cc169a6d))))))
(br 101
(br 123
(k 7 10 0x43454c3d031a2416428b88145c545418e854b5e33033469a8923258a022030f465ae9089e98b1b21e94d0e2e4848da1f05689392331d32446e32465219bb5e06a505fd0e2e0a364d0e1a264a6a34c926a8e8a1c5d926321e8c8d790a2ea5237295490b085589322651746c3da2233390a5add6a5fc744dd6ad723a8ba36a8a16254852ae8d8cb260731)
(br 129
(k 9 15 0x105131ab9310a27fa3a6eb50eeab2629a91a55c5c1dd17559d45c9621f298ad4ae163315362f0f19a588b187a0a1630b14a5899b475599c3e531ab9318b8ce19e1e07798aac22e6e26c8b98aa446a8d92bf0ce0f30f324334ceaba383fd44669725491c5357e6495c324f9558cda6a0a679b8a898b3d1232969ea3cd4b0cdc55879254a31ad1a649575fcc62e9f0b1336162645061ecd21eb13f826258aa4a54584a4ff234c53a595a88f47498a5e9ba7d7e21a468fa8b16f45a6c5fa0a9f2c2a0a629964adc2349d9c8a52a69a554a90cd62a149188d98a74335321e61e33556829fd3e0814eaac3e90a4eafca09399aa3a8b9399486b28c98afccda6a341a34d0c3395289d2a4b134647053388123633aa27d0da952a258a628d11aa31314691b0b18ed44fa545294c58a7f64a9c529622c426cc53ca960a08b4f54a79152950339ac7f91a8c5bd5152c141525191a2a28c6752ac51a13154a55050a5cc6364c6469ba8c4a91ab16484f5632914682ce494a2b210fe8593a2dd1945d044e94d51e3285cc56ad7)
(br 135
(k 9 16 0x12b80cf51911b8b9532d1a24c90b352266b8d7959a339040657054f824daeb15490568da4255925895211a648d15298c6baac458b139c5eea286671173253e689e43448d9a9628ea741d458c5e868b0fb0f33d2366a2bf2145e3b1b428c99c88eaa445cd1a0a6a7917e538bf548a196d3e9d23a1e453a366b1b26a15e865b9434d5ae8b4ccc42868b5888b3ee4210b4cd044cc75a208b98d0e2f150994f8b74589b4ac9f8584d60a9f0a910644a65164153eb712a54b5cfe08d3f89aa7cb69946cb38d1afce54f231314299a14e5fc0531548790a780c144c90280b345390166aa44783fcc54e6ba565616b31257518689f2322fea280a634709f35d4a930cd9a9234ad512631b428af15273a5a9e2f4d16e1324dad4a95f845cc5355888323c93256a7668a510a5493313152bf09ca6ad14cb349aa5ab1b48b522ea522e95242a087998a148992b39098ad57e4b59a2a4a74ad343c885a872d4c57e2c422cba66add066ba64c248c4a9526695f9ccac4f8d72dce651c8ba4cce51d172dcd7458b1162b7162d73fd0e7a15f2d13c2aca93f91b5398c4a97e90a7ca1c5df6f9)
(k 9 15 0x7ca427745c54992a721a8b9177c9239088ba2e2ad721621680a7cd7918c98b84f8ff2342df218a48e0258be62a06b4ca322358a9f16a55b5e435714b95a2e4651342c8ea8e85cad175283b93f0143464c5d0b9192b83886a972b26b232af0b7c8fb1374e56a959f6f925620c9f7dc1c23246d85522650713f61669359c9014bd39a588d4d42653954a3379233551064fb16af239090b1164f94e1564ca7e6f2313768d0c9193748d0b7c9372fda28bd5c909a23e4d1a9937192b745880d0e2f4b8aabc474ee28ebf3394e2ac51bec52ac5ae14e6bc14919f68ca04559f65fcc53e2bc6b8671fcd754ad4838838dea980c1414e7f4a86ba2caf1fd52c914e6baae5628e7715f072522aa8b82adc2655224652adca71170782c04829475f8b52fcab3ec257298394b055499c26abf3ed322ab1d55853c8d0782a7c12a45ca56a20e52a548394a8b8287dd6d4755b5e4219b011ae96aac15f4b8e92352daeb525a4d53e2872923d318ea02bf13128f354f8a592a29d532914754a97356bbec35d624749ab5ea29093d80c145467a11f51968a3146812546b97e91a2e5221439a548b0a751aa662c98b8b13345ba2c3353e3b94eab2029890794a6a2a498a7439a363abf1294d4ea4d53efb15633a2e1cc7f5b94e15b4593eb729e4613e57c5cb729d4a83c15a222f2d024d6f4b8e91d4b447b360216224c8f66cb4ceb50b58ea6a2d6622c4a1aa42a4ea4fa665abf0bf28e622c53916221547318e847a8cbf11eb12565ac9146668ea14f31649214fbedf31b))))
(br 131
(br 141
(k 9 14 0x5da848b9f28f136c71ae959f2484f9509bc8589b0cd28df24aa3c28d52a714e4db1ebec906b99b2927c2bc38a2e52d126266be6aa0750991d552d745ca4334a93a8a933532f919a57926399171796afc50e0235cbb05fd353d39b26622ecd794894b35a229ca314350a548ea5abf272cd7c94956c2d439a86b6b716e284339768d538a72ed375f1457ca52c590c8c64a3a1dc5f6b92944d8e4752944da20b926c952851b392ec4ab5c2ed1a18f5b498c74d89b4cc764247456d424a9394dc84949398ec4ca9afdf2d308b98f2d0994acc69a19b390a3639521518bcf45d98f4d4acc5925349fa732109f5f9474d8af27cbb4acb5f20d350a546b846b24d78b8509768d639f2a30e65798e4d895176d1176c7468a735d52b1028c85549ce2ebf0a7548af29e72136c711aa75d9af2194bec1431d948fb12aa19c81cd4ea9095af94525652a14065617e6bac423d7e7dd441ccbb17ea99ec062e0d7a4cb4428e22c33f50ca43783ea6da629df66b8fb1362e26749d7d43396392b039aed1a1c4998e8bb66ca5a23ecd725657cd32be8d2befb5dd14406a22349d336ab331264d8ee27cd70b299d1abb7d8cd26c8eaa4de16ebb69cfc5b84aa9c29d1a28c9326d42c7af89b35c9569ce64305)
(br 153
(k 9 16 0x21ac925af9066c353d0a29ad8b234b5f24acbb25612e855db16831722e11662c5cd117e256972ed8a69c86824b46293641ad485a5aa0a5c2ed8a85c8c89896b5e42d37ca6469a2e2d48aa1a4acbb8bb252307c89550b261ad39e9234365e22ac948c50cb59a454264d740517174357f4d0b128e1a256836684799aaf19a971212c65667058a6c58c2d2e57a0c22c954baec90b5d6a26c63a168318e2c4c7314434e29b4baec4850628c63ac44dc852ed796890ce46294e42cc557aecd79192d0974a99b2b256255771711e2c4cd4b8b7a6d4633466a84b157c34468835092a28dae1f52d43536c7648c90ea556422149925aaa9d61a435ae8b45d7e172509aec71ae9fb44f92725d93935d3a2a4d71aebb96c8417671908d72ed2a35d7e12ac935d470d69ca4698d327264c346495380aa442a02d1064a5c83548a92e5a6c73d9431a290aa4485421a646a0da3552433914263c051623ec7038d44974e60321192486730d4d8852bc63a6cc5090d4c37d355e54d4d63aa4344e231d0d2da28671b2a55362034d54890a835b62a5e5631c68a5c6396d4b6425461a9b14e57a46a912ec50af908af68b4d7705)
(br 144
(k 9 14 0x1ec5198e9b16a5097e8b18a5b8c718e9796aec2e8e23153222c4a4e24cabc283635798e1c5764ccb54235c54aec4b95e5dca435c3bb152e5795f18a975da656a2dc629522dca9315262854e972a65b95562abc20d5e3152e29c8307d4698a979faec9c9364fd52234b908335a846897250cfd6ec782cac29c6b2b6335a2b708935b155e2342354e19dae57aa4578505375b458d715ea1b1adc3c95ec55dc8c4d95227cd76289f07162952d7518252829c446a66c6a90e24fb155e4ad3926c9f846ce52b9492b4e60aa963825caf8f8af91dbc4b95e3384cabc2648d94a0a6754894cf442d058b6315194abe27d320ea5a83e99caf41ca5521f4791f2712144f85f1c52e53a658a0a7afacb0527214e50a7d0a5b533411362552e18c6399d4e57ca51b3f5dbec0ee9715e6b12e9b09b4ca2eb62bc971329b22d7612e2ab39bda7f5b2b6a39329b132a3a2c8e9321331d5489b15b8ea86726b13f50850a6483578689f24ccfc4ca2d2ebb898286b61ad1f3455e56d1f63ce409954a4e7ed70999faedf6d3)
(k 9 14 0xcda3cac2c6522c62efb22666838ca49958c2ca3a261629711eb9083948834ca86168b2464a5f60a1474c994cfe16a31161015463f630a9336c6c59588d11fb1929a8aa4c57d8b0a845894d6692b2b2530d17ef985abc4c561858bf1d438b5c6bc1485b261a42c85c8df2d30a10649c5529ca6e261628999b512731f958d71074307154c5c69c7df650414313b8ce47119b4d04fd439ca8546388ce26d924bcb16bca616c70e21c5628f833aa4c58b87cd1c18e25c8f4ad86533f85885cfc4060a6685051a8f2a28597450a029911fa69c52a2544aa64a89c563639584da2c20d6e2c4a36baa45c9369f12e3d8af4c855d369735ce2959184b91747a542855ea90e24fd42c789aec2e31d1a6d117650896a6d921920d6a126e3b3f69b1e262528eb4cc723a5253129b61968a1136c9142d3639a33f1921a68b31c64cfe530d858a0cb4162bb152a39f8b163863b25a731058aee2e11a42aec508a735d52a39f8a1a7ea363ca5f715))))
(br 91
(br 166
(k 9 15 0x64942bb2bc91a3ed30af50992344d76990f10f50c3450b1c6491f508a111ac953c0c4591b31caf5088fce51d35da6d12ecbc648f940d1b2025d9ad4210163b4d72284c9434f9236284c99bc0d360bb91aa48da842a51ac953845d024055323098c0ce2b509b52e0629e36c922e4fd1b48d37819f2a1236d36ba8c18f019592314e1365c94e9f31e822ec8b31ca980cae1e136c745c638a754a324e4bb2a6032b08d34e7a23656d18d91b48c45cdc4dea234e831f14e8c9a2284a747e832b81c1411a6b5c880b4da20a563c3d010b581c7d3608134435aa64681a342046d4c9034688d54b254ef712e10f41a032b4f8b5818b57c88fc15a24ac95a360e26d819520678d9772368a341b51a23552c953b3442d4617268d2d169687c885a65a3156994b25b0b87885cc44a5171713140646d17b92d23d3108b649af29155988a98e89ea3602264a96bb44968549f662f98d819e6f0b23f1b10b23d3238a6e8b0816491b508a0a52989a28522d32262715aa6e06bf)
(br 141
(k 9 16 0x64b145d9296984291aa93e54620aa9344f949a849189f50d1f31480a3ed18296a44c8fae5a63e4a5cac94a3a968afa58f969c4d42771a27c8d119af9a1929162a1202b532468c14829f30f958a134c94be6268f21e2663a48e5221e28cea1d4812c6be28d331d12d639a32913a5894689be5422270323b21206b12268089958be56a3e47ca268fa8cb16489fb1c8fc0c63976ada3f210da22cbb2151ad182a6c4744f9775b9191d878ada7ca905b3f976d18292914619cbbadc8c8e9f30f24619c9ca7abbad8670f63390a36aee7f055085d899549f43693e47cb154a344f952cd64a9c0ba8b853a149b56d32a12b6b54a642284b534c5096a919a7292068bb2546123949238ba044693253aa42532346b45624846995b91a7c4ae7e9e858cfe930323a247294686d17436a6434d23a4a167ad182b5c4b62e9093d475a245cd794896c5c688c935e2f298a8c901c6928ba35af290ea56e2e1526897c4d94e346b66d4cc76621032911d9890196a65f2bf)
(br 156
(k 9 16 0xcd09d9589fcaccd46c8466b244e8b52764266be4486ba44d214e92b9692b25689dc49699b416494b2433743d2d23e668d328642286274123e484cd95d7df209d17268a952e068a7e6b23d4ab96994b4555b26e1f69669be44293635a95431311f81d7e3a63103486ba2568f8a189b1e5a40cd146886a859225c9d0d35291ad111a44cb8c7da6b91ee90a0606b9bc84f7b890331c63c2cbb0933d9764f176699ac2fa2a9192ea389a863a7510f25b13456a644ccd91827d1a4d89d6b9432109734cfa468972359ad1a0828caf2430f4b5425a9a75325a1af2144c96c7cbb412263592115e69c4c50a8cfa29d3a44d2d1ae688bb50cf4ba3459b237c889c345dbe5030c9a59131524fc8d76a71035185dad642d703eaee2608b89aecd62d41f5f2a1518a17ba6c698bb34c89abd4210b9fc3c358ab2334d1ad18ea6490838a752e17681c4c819c438a8d6a12e25ce30d64854a06c9538d316b210c981a8dae3dd03106972060d68fa36422347586b4d7248c85cfd2b0da34e2a204c9146754bc348fa5612d3aa5ca589b1c4dd467b93722b4b89c0c476422bcd38991329cd726546f95082359b2314a3dc3b906294d71346b4da3290a11430d14a5c942c78989b11d9fb5c26cbb9fc4e06172ada5c8795d90a942c9723350d35e422bc53c0c35b1c9eaed433f9584ad42a90a5a9d43031722753615b4f9528d2854e13a9f6bc864705)
(k 8 14 0xaf25c44cb0ae4d79faa4525614c494cfd930d0c647450b5e522971d47c5f9470b4cbe4859724d8475294da5e26c71173455e15541be529146898a9345631d0a34db24d79f91363863ca4284bf68c74638c798b24d7a5c543d8b923cbf35d1624d3635c9b20cb9334504ff05959832fccd23a19ad1a092d7ca66170f25a504c9988359171710f41a0a80b464622ebf94bdc8790d2a498a2b65649311158190f405156894b4ae434120248d2b9087bc8d0f1aed398c753223cbf44c47e970309b6384cc561a29c45afc86a6e06c908ac2da6d716a27eb527ec981cae521370315d90cac35d2b90d6c43e262830f12f2195cfc17e8b2a5623dda28ca024dd4b06753cac7b91d35da75b90c8e0b2f))))
(br 141
(br 76
(br 107
(k 8 12 0x2c44686d9eb44588d32b7052fda31d1632d1024d50305dcb66a95509a33920a7d8918b17d9a73f548a51463fc8e2e2fc46a7b2334e062fc3f976fb17e1b52ad30e64f4da4ec8da32927a9c854cf62f0116a559f66994b15669a550129c5587f7d87f69d6d4a43c9abec5d952d39f94f1a69ad549acf44e5358e84da867b5b91c842a4d39e83f91aa9be84eb442568669cf65210a62c5d031f63157e56c956984aaacbf29d1ad110a9685aa54bf3686897d1aa9a6887a6c4f828a155268b1481c2cabab7430a634536346b6d38e8ab0da56e3a2a48b4e99414f4d4750a29c9536a84aa8fbb08b1116bfad8f70851cda254ac422eb6bfb4a366b31)
(k 9 16 0x7da7c5796a64889be61e324bb7d91369a3c8a8479d5f24fafc16a2f9e5054d9030cd7db4444e1e699f6f907cac5053368689d5d1e454459433ee5a9abe498a420a1ada87232b7312a71568a0608ba1d1c9ad6df3575f99c909f252d6a2432d5584f8eb1f1f313698f927df6152674d43aa6a1c4d33347daa65af95f881afc2bd42475566992320654cc4f95f9d45f9a22fd52152bf7cc047ca0a9191f6989acc4f95fa7eae770c555898cd466b143e531879153355743478688bb4aa3c909214c50a51d5b9aa7df615e519167514345b24a69f22190a9aa7d7f170d18093e1de262d44163e9f4d83458a27b1d9093d80a872309f40e3a0be9f9aa5243da3315fbdc4ae9a828bf7c82c55266a349aa8468913335f254c3c25685335a254c142a4ee4d606bf2422749ab35f22fc9ab3552fb3390f12a54885284c523446b35a30519a26d354a88d54bed7618b2343cfb142879315fc745fbe44fd521cc7f62c143351a50a1e56e0a16c675f93115b9895b9097cf9176a17dcd53e102c50cdb0a021f48d98aa592a7))
(br 66
(k 9 15 0xfb0f95a94a3e5628f2fc2fa0a4153633444da7031f6d10a189be43e50f1f2aba1a27574791526254882a2da2818c9131adcd5054fd5d7e67103262a95f8d320a7caac82afd3e2947dbe4bf14a8e9f29fa39dc4c53526b21143057d8c9414ab162a89f2256630f095988671fc8d9486d224a59abed1e0c5236531521e15d93315fc5c4fa262d5052468794382a7d3626a64a3a4a6872321e22d036495b8ecc57ef71421430534c89aacee2e43b8bb519054fa85f6284c943cab4144491d224f750c4c44c953de1e28c9564d0c64a0b1f1f282adaa693e44bed36c722e2a498b1e3a4c52b3ee9a4848f82855c4df229aa118eab08bd6d432312ba69314ae2e262c755c3cbf1524786d31c95b443d91aa950c142a4819aa522a60a335f2fb338a50a163923689528d21e558cd7dbe44a9520df1f68836a34a950c157648d0f2fcfb142878f97dc5c314a18e8cd7caac47cfb9091f0a928beea2688451749c95b3eea28c94543054fa9c2ac25663179e850c5c40962ab22e55a74589568ba366a1428d0699f731ad8d1a48f753a9415331a492ac9a685a9712ad4339117324aba597e53d5b6994d4fe1f5122ea49172a4bfad89f162a953cc453e1e91c863a4e43ee42a6a7a411439ca431d01a54ed19e87da866a256725b6426d13a137215283791a28a95a212b2358d260ad7)
(k 9 15 0x20a7cc049f1ee13511b1d2fa858f131211127c9c4b94f8c92ecb963bec828bb11aa14142363ec923ed3176fb63a6c91a622629acccce2b84a95df226321262a940dee23a64cc515286f98bafc9181433954d3e0a5f846b1c4ebe5f63e602224a928450a5448cfb54a357618e1ec8b8fb9f97d528d07b508f98f93f3e5177da5592a711a50d2a22c4b5929523a40e5250e2e9aa366213f94a0a951394eb1d033d898a34919571d0e29cc148ba069cb251222ec92929cc74408fa29c58d251a2928d4b52b298a81628d34cfa1933944891d85394dd248295690a2f01192919217da0a4c469c865a95528892541d5525a845e5a95648b5469c4255924144ab2454a362f011524654a2556a8107529d1a3d88bc04a744a869ad714a2e69a539316b8b532455c74cd414448bb989395299a224a582cd53e27c670b13343a9762accf138c83a94a50c4da7470ce82a9c2c6326997e5353f82b5e0634c53cd4a19ae35da64c57f1d131454ea339ae2fcd7698bb176d77dca4a693e29602338af1cd0318a46aeccd5383ecd3529fc9faedaf05688a1a57050b532686296574b0bb3169e13cbb3365652d05a1aac5894b256bba894d809570e2b198c3c3983692a733162abf25a224a59a8950b15851b1512aa5949293253512ab198bee2e11fa5ad4afb244e6270f34c54d5ebf0b13fbec4a49d509625f8bf3ed9a6716a4b57e698b5335f6771314d4334ef2d8f8b12fc80d2c19d56cda185f9a72989d5c2534ba18bf2574b62c5c3361e4d4cd7da9df28f)))
(br 81
(k 9 15 0xbf17e12ebf4cc2c90bec5397e23cbf4593725cc729e962073118f152862c52191c14529034d12e31d0a142a931e9a751ee53a65371d1f65389f9a69727ea73de1a26c629314a48ed4552a72164bafe0644c9b1526692946a9d8ec915211396a464fa5e667b8509934d23e89c158e13626abf26d332390c0423a90a1a9725a5f9a7159989fc343a9024caa64622b3f252828d34cc84254a7918c94a48169c344750da6a2a69b1e96434a584ac14999fc85f6d70ee1de2627f377d8698cf133ec3b86769cddf20c99fcdc9b8cf032864fd578590b3ed1369be51e1ee49a3e7b11e89c2cbb15269bed2e25c52d0b34cea4697c2ed2e0d33a8ab4697e2a2ac3a956d37cc4c45482cfcf9898f98fbed8e12f4313e48ca53b9ee47481a952e216d363c7c558a547881a1b512852e25d0507519d4ad363c4c13f2d4352e43440cb49d63bed721dd030c92d66ef93dc3a88ec8485a26476867dcfd52204bb050ca5527526e9f9a6c9869371923ac344ccce4fcea7d7c89b99cf781a5c0eb2d4b9336490505f4691d4b5934b27e2ec2b9d65a9711da594b21b339493382b4e2628496a5c44e5ac914d4a696d38f92d094dbe5b43129859773f09d7cc7df6c74d8994148988d4d84567ef931df66720a3e499508c71f64fe46a946aec1f250aa61a669030cec707b509f6a946b254e1c45f242869f33747c7c93548469850b4e6ef98e8d32d4c904aa6ea969992f98687ca1ac92ac1f642868951f5f2d38accc8293347ebe2ec9b4b829e3a8aa333f47e961534b2424ba2a529f29b9bc0c34d434a86491a6b5485291a294fa4e943030814054aa913a4cbe536254a14844ebe55611aa95dc8c8c882cfe424fcd38a87c9533f91bedaf39)
(k 9 15 0x959f63251685c3c64b4c859f654a0669a7c4f9f63eda2af16a7d8d157869c0c8a92b42e1e455a67db451e2630f20298aa491a1e54e2ad10688d3ada2c9b919f721217035f99c15285afd1627c9bb243251633afe064352124280cd486c2cd1246bf579dc48cd34f8b512143498d351d5aa7d36f71131c4fb9a90313f0d859a61dc7da7c2432b3b9f6a96284550fa18ce80a3c2431d4060a919dc9f9a63393e87beda243c99a1e9f2028ea2a22cfb87b44a4a626493f0d15b998286b68b919f7210c985c0d7e9721e48dee21e50cac82a1ec511310a66c8c95c3e6a2fc4dc3d8ad10bf29a9aa36465348d8788d2027d3160a7daa4ce414bf1ee958f74dc8c3c89a9e48d95c3cfb4f88692910d3bcc606c513f94a023de62a964a9c5f858c3454a1a85ccc5492b628629533f7dc852e21b4b42c344f626a9f858b52a537237b829cb539a5412b33a9d0a3ed2ed11264daa485a2e1e10f98aa419c975291d54b444d84dc76b625e967dc85a6d7)))))))))
(br 105
(br 106
(br 125
(k 8 12 0x12abb12f4ba1e8dafc10eb910ebb968970bb96a1e324649cae483aee0a12e43ae421e32c513e46d0ebb9aaa421e1e1833721c9741e5a146b92b4bb0eebf1528717e272635c8ea2fd5a5da5c8295a25d315f8cb5d8bf4ed2f415829f93c348d843c9e1a49c4a9472d6091b44d760bb96a5f0f122879764353f271769aa631b5fbe48992d4a862d251313b414759ca55460ea43a548d91f2333b9684ac9e1aa32764d92d43c4c28f2da49074fea29cc15521f486a3e3e63689a444b4ea43d0e49d1f46d3ea15f852c4c89d04a0a7e294a09ee7628cbf2569b1927618d3b5189f1ec635fcc55ac7)
(br 76
(k 8 11 0x13140c137214f91d44cf923e8391d4dcc44b93e4dc8552c5142478c94d91326d46c109540c4f92f218f8819f28f2067ca4262a1e260c5438874a9172113d9092396be60ebb2627c93e07d4c6429f5684864e9f2063e50790a1d7610f17767918ad2ee0f212369683ea7cbb90be55ecb23a4c61e8d8a310183abcad10ebb12e5da2c3ea4e4b8608da9b12e7d5da7e4248cc1247411ee5d9832181898c3c2ee464fc9c28c9d27cbb98c6c8795d8095b4f9772121e8da162549f5dcb5f2bf)
(br 69
(k 8 13 0x1361464f92143a6d825b91d2330316e2dd064dc34202874dc85733713140481d26464de3a0dab92744eca2ad90881c651d26e7cab7210d6475ee5dc8e8218e43e1a4de07192071d126818609f2799d977210758597723a7812f014c63ac718229b0f476630d2762ee0b2199afc2b6424769e10f219b852c7454c86064d498b1c14a56cc58e86c64989f3219d882aec35976bf17e2964282ade46cb0bf999f231cfd8e8b94044daeca0dc44e90d5c8bb54c16430718e4fe3a2967f0b952bdc5f9215bd6e822fcc725e2a646b723a51c56973419094196dc4ea14a609f28f0f9339eebf1825288d2955ac720663a1a2e4ad106a590ade7631c4eadca98284b5215da9428d8251c60ced415da6cbf14a0db212c8d686ae44cd4626d7218430ce58e1f2615fa850f13)
(k 9 15 0x10754aec44df2262a95da3c358f9177218390d1725dc863e97172226a14855221c5060ebb4a91322631890a831343b15f2af1764c61abf098a8290b14c12ee3e43443c857e9f131505215687b284d60d68789897284ad83886cc41ed5b215fb1c3de3e21a90abe0e1724ac357e1ee26c54aed0f1315e32553079f89b0ea4860abf4f8809314855b0720e5184069a7b11b3156afd8e44c578c7568975c8ad27d7f5b15e568f9a6a0a40cf915a2b57e2b626c735d2c6093e48d137ca069b1137c89b2fd3ebb087ae4af2b49f90890c4df214b13638a522690a5e91ab606cba09bc28d7e5d825c9ba26775b835a26772557ea127e9b93989ab61a21ebf14207750c6d0eb77c865ab4bf10ebb8189d8f98dafc4857ebb11d818b710ebb90b2d3e226a306b8da76b70b7358f69dab498a76bf2368e8a59088714a5198b2d8e2ec609762557f0d09b6297612e5dc857e9f136628a360be42b4d62b60e182a38982b955294f71f13943c4d3652460a0f210c7315fb1e662fc60aecad97e4d97665a7c32e1e09d26eba9cc8626f9090ccc8cced7e15b21838529eca598d3b8f91d659050a5a84ad35996630874dcee26c70c94753644d6e4dc5bc4d5a44d762269b2ed7e1ee2dc875da94ad65c0e827d))))
(br 100
(br 124
(k 7 13 0x11335c49e1afb16a23a86cccb5899157d9af39047c7626535f71b22625e7d6badc1f626435f61565296b1d16b0d10e7d4d8a112f96a3aa523aa36bb0454843a26a15b891cb6824e52d2374d13d548c557976879985195f0d46df612d4da1d6b070d712b0f968a92dcaf3e92d28c8990ebb2dd1646df613651226632ac28cc61033755abc89adc0c7318d9018a94b2ce4dc8d1b96a1d6acb)
(br 99
(k 8 13 0x1825b9f414135adcfa21ac145c4c42c5b9acfb0710680a82272a0a026b3e84551f35a174107d2bcd6419290d6419bd47338384b9069d8a19495733030ca4d655d042ae9e17c7da0a2e26ad11f5190d839824a50d28280c7d1356913182306264344a9d50583cccfa0eaad45a6c26e0e518fd5589b2927d25a95116a36089792b4109b979ee253495192b33133518717b9154a52a3043aa52712565e8b56b5c10d9caa546142af8384fa549b13313f0d4aa8d8210741a8c9889ccec7560a549cc4d5afb)
(k 9 15 0x1ee5196f371422855a5a91d8d85456147cce5f1312a1ad0b10ebba7929416662ec8ea5e1f50e9b5ac1c4544cc75460715aa8c999788ea6e0e1326b5b89f1325aa6c4c96aa38db5c24e7b5688735e5e1479ea1c9eb5e3608798c560efb1762a48fa26a15b87b11354adc9f5684dab44ed5ad71524a9234ed5acb18216f4b3dc2ac7d4b96f1356846adc94a5e4ecab14662ad15ac16bd3d1644cd74e425cc535d2250bf45783ecc4389d552252af50c1c12f94b5c9ca53134b845a6c1ed5e2267b18c9f4bce54241e62ad09b2ac951ae8b1ae4da7d5ac1998a90c52855f07083a455e4c552cb01ecef3941d42146d727e62ad15a4bc93a553ec17d9071974d10765ce44a493a674d3d8cb9182a4f646ca60e246cb40d844d87113338ce5ae14697a7cf709f9792ad756851b5d6e0a943a6ca30f62ed0e958389b28c0daf747aa4519ee8b11e438439c4fe9565cc411640b5c4e502cb518a34a89515a4ab5d3e10e770de2675343a544aa7d36c15ac345b8ab12e6b1055ba0e3e11d1f58212f35d3c35a3f4156a5c47cbb26542b78982d443a665f3715a55886ad50f134d84dad41ed36133314a9eead15a4153e23e6f21d0523e8da5536c109982addae44d2f0ad2ecb7a09f45b88707d439aec15295235cb73dd5a8b23a47672456825065213e5bcbc8ebde629908ca5323b0939608d71f6820da4a92f86a1cf798ad59703)))
(br 91
(br 104
(k 9 16 0x1068992f2fca8c4ceaa11074753711547696830879cc4d42f941425cd632cb645497a2632e7af9065cc6468d8cb2fd2f8ad3505b090b17641cc432d139c90744d76485af411aef9414ada165d9135094112f2182c76964049cc7505113404d68590144d77418fa64236d7288835089ec8d1f14d85a3e87cc432c833ec545f8bf91a26fda084bcbf22641c89ce61697c34eaa11423b9069ea66520d797887b2e7a1067d89a6497a7a1773d89a85f24bc8f8d797a648fa46292998da7e0a8510611b9ea85ae27c932265fa063a4045daa48ea4c8fa4635d5b8da7e0a32c5588350a1c8e9771311d50afdf2b513b4153e2724063e7723c86901b3a06cb35c47e9a47d2eb95586b813cf635ce60e484bf8ed6c5f8b655cdc7ba428323a41cf910685246725dc4d421968991fb1a3a40dae0bf1319641bdc1de2641a1c89abe25e964f6466b9cca458e5248d1b4750147e9b055491f40432cd79187bd4d038f86b2fc5fb2e37310d732d0191901899018f91f90d04122bfaaa7232d135d836c0daf2912365a2683894c6dae8fc142a92e23c6b93c1af3d20f21399ac45afcdb1d19635849e9b0b4388b5f91d89be5328d12f8590b485063dd051726b8f81ae5f4d2448aa0a90a0e0e252468fb39899211073153498a4242cf71ae728d1124c5064788335cf44f913484f74161e0d67bd36727d659152528acbc23f4d4be2a292949ae373d1072113d5263690c15ae35d1f0cb3ea524a49935cbc0993e9435b20e0e659ae22c991330735cd72107dad93f839030ff4b6ba3f052728f8831ad424f55f414993ec4e3aa5)
(br 90
(k 8 14 0xa108e95d465db5c13b2ae8247e528d2268fa0e9956856a34992768da7c8b5f91d2768da7c8293756c2ba0e968b6b81647d3d9063ba349924c2729d2a4a52c88314a4caecad13252b5e968b65c846b8ad35d1a1c42fe6244d5b32cab0d713a49ab6b74b908bf609a483a266b9133dd963054d5fa063a4ec3890f20d02cb09f28842a733b52d02d782c3442d0627cbb0be7bab47ba0a838f8832eca0ab6261c415b4d85cdd13262835f93f4ed1f23a94a0a712173710e829052fe9a836b939133610fe5da2b2106d2051e11ea52c82ca94fa4ddaf4109d2aca9468891f4835287f216832ecd74ccc5970308385901216832ee0e42cbb8983e8ba4cc84949564cc4c52d06262995d91380a1d962742ca029885952d425d203610c64050ec121e4191b4f9434d10143a657ef9)
(k 9 14 0x65b1c868a120490a7c44cf79f8bb90aa489a0246d135092f65b1ceb1d13f6b8ee6391b32d3e31d4a242cb54c1421e44e0241a84cb0cb9191585b5d0ef923e658d71ae2863e834dc5dc4c469314e94b09f28a154acb8186329485c1c0ea6b85c4c35a162946b8fa26ad0829ec9f21d4acb6386bb04ad939a5996631068997e52d0b6b996877cd04465966b8479af3f0c129643371965f92f52daf4d11e6baae3a2729fc7456e5ebf04fa5e894e92152b2c6092152b5e0a2743e88752b2c5366e21e5ed77c88689cdc5213a88f35d571d1ae1ee89ab58e2fc838fdb8ae446ab61a32c659ae9d29423672b914a1851aad90ca414acb638c135cb9868d708d4eb2c41d1ab91ae4ed96a590c143062a4a42349f2fa5929295962a494a757ef9a78cb2e4ad15a52b5c65883272cb529722fcd760907234839966ba955a591375f93720dae4bd376589d196a5176ad89c0c22a90b5d4a1825905994a42d74ebe4296261644695a6b243075c844cec52c4d96c7a0a2c8988dca498a031d6b883234234d71d11d35afc568b3d2d1a988facb0a7a972d8eb5ca591a1768d106a5658a0c1ca55684f432d6e3b4b6ba2c46d7e6b96165a7e42454a0c2c831071f25247e8250c4c0e33123c7da482b4fd85d066e899152173141afc41491afe929b890a9506d723a82a529088f246d710aa59f6820fa871445fa349797e7b8bf3dcdb4198b2e0642c85a0c419770721641977132163589f2453a42cfabf06b4686b3e8a5a0d4acb25a1766594b85cb64652d038e8bf2172f878bb32d031061c53a4fc52b2cfb4b90b5df299)))
(br 85
(k 9 14 0x304992067cad48e9fad10d17e91d3e47ba4299242d160a6c475054f860c8503a08405829f1832118a60c0d322829f11d60c343051f035a935534a6c149092710d4fa3a772e50182b044aa724f66a8ebf5a31f04eccdf24c92143572052a3d16b92d44686f52b1d5a15b413e49ba671d21a63cb47c90d5c95a474f95a83ba6d322827ca743bc75a33960843c0c609f27711d68b1e3623a4c88aa3cc1a0c0c4752da0b1c31d1aa08c78eb45fb1308ea2b3314a23516ad639053444cd47215a890a643b93eb531c9ea0a2a4bb4cb46364344a94b4ed16c71358da3ad17eb5c9189f908c122a90b15f207bd3d4752c4c5a54a6292a4a52156ced8e2463bb04898eead8187cabc90a7c3a91b4fa4227e0623685a7df2773dc4fa427cb5d32282548eed71ae35e0a1de3b0d21e56c0c2268f3389cd5d373b90ef95a81d64e8f27c4a93e23b4742d1b4799c9394f8d890a244749535a17233e55e4f9dc404ee4f89111a6781a1c5a527529394c52a11b44e728e9ad0d2433146b1da2cb)
(br 82
(br 99
(k 9 14 0x8ea8cc127290a82ad4d89b1824fa54fa11d4db05a31f1fa2e49b11f06f3a9ad7339245460758e8d19c9aca30fa13a8ece5722449da726750a2c3dd3943a6d8228c948970eaa3a09ac3ea6c2891db88630bf3ba0955242a194a2d5b131725082ed35a22e49b29ad13385092b4d4b522504a126cb917224c8b60b463a22c2435594ccc42d4652495147133582f92a6b0d7134591525b2147d3344d374156c1c459a208b50936474a9c84fac113e4d9414552948516adad83ea8c456660679d90e8b242d14d88ecbca9a832123699a8cfac12521ac9f0c29b0d68b978970fa9b2528b9093b46c8aa533351ab69212922b4145ab42866a96a0a1ac4ed338aa8c7ea3e61a0b052ad71ae4b4675c819d73211229886790a54518ce1d463a092194c4d5a0755ca8c950a331c4c26e26f94144552d4652a4b51912a1f693155189f4660b4d60812d4ac153ec12261372990ab452e6a35cad948952e46bd269a7ca8e36272988969d6821ee5295063a092d4c69a26c952e4ad94a8c4b5ae56c846b8b99cc160efb1394a93b5692f4ed3e226892546b57830a5487a3ab94993b21c21e8acee6220b3b90a7c4749e9313642d460af3b0b26b8ea930dea31139c9ae876090b44d5f413e88ea2a474ad37d3c8aa43071214c61e2626bd3e3214531484989ae3eb062b3b2728e93996941484b25048ece5474ecce25e9d95d47609354852907da3d055b13458a590b9d90521e8f2d1054fc6c27c87b3a0b272762b4d622c9fadc85f646c8aa521f672752444593b4dc3c8290590a7c4d88b3592f44d053ec75a2cb)
(br 104
(k 7 11 0xfb35c9b082ad53e578b56bc6c8e87b272fb5c882d3435c755f070839f689ce490b5cfa1ae286268b15b939726b8e91544c21d3b0f12144d054bc747ba0a0a321a49213de6e4ab5d36254fb27482c753ec12aa9c8835a89d1f58243c414cf1b45449e0b1d23a4390f829eeb520a8da2a8eb051e485054f84744cc8443ce4fa4798c416364dd3d4be2a20e435322a9091544e7287d9c43a4282a7d5ecb)
(br 124
(k 8 13 0x23b0726e2264fcbd1b4391321e0e9b04b5328722657a8425a9991a3a095968a136a6642d783aec7d9ae4c9133ee3635cbb4749983b144c94727a15e433b1164c91b7d88b272613ec4aa665a8729643e7a12d9da2cfb061328f21865a36a6642d75d85719c4090341896cc576875a8872276741c7d08f3193943ad49b89ba7d0efb17648a655ecb053d2f2d7d88ea5e262ec9741cfb628a311b43e9e9523b13479134dc9921e8387d89a1d3625433bec8e85719e5a8f0fa4dd072374f2727d96a1d962163ec45899a1d372f87cb4978a321d2f96c544ea5a54c83a8cfa25a31c1df7212663183e9e4a14cc75aec1)
(k 9 15 0x99ab51b2ec4aa6e21c953dc99c15361172f3dc8da55056bb048290f45b2c5697627297c3ca3c6c82c9d96fb11d6b8815c84c532c52e65e26c629728f0fa4c94951843a65765ab5e363ec489ae2663ac51aebb11e28daeb5838579ae9913e4e4ce6bbed96a904edf697568fb25cd70a9a65af1b01fc63a0bed5a1ae50d0533075d8fb264264613ed76d7132177413e9f6af65843d361f576870fa0c7417da5c499761f54625b07415f6d7608fb314bb2d4629aea312f6291d23abb2d5ae99049becb5265aecb5484e5ae5ca8c152996b9391f6975c8a135c6ba3a995dc1c899f6839414749d9ed076b84bd077da5d72ad0bb4d89b22683ae456bed2e4ec5dd4ca5899c762aa30999ca0e82bedaec10fa55d765852f0c12b65f4b1ee454ae53d415d8968da572547d608570df4156cedaecb458833147da36ad137a98416728acec5ac6dae2b4a1272950d74ac15f6c11769da0a2b4c535c874169e21c609773ba0893c15f6cb4fc847e82e4d69727e3e050a82bb7e8bb5686b60a5e262642b626b923e22e26c12d51e226fd2b499314b90674c88acbd213dc379331f07b4b90f13a0b0421c9f60ad53626412a998d8a0a55fabb2d44596a8f89b22ca0c869207d8cbdd219b86141482a6430d052ac16b8a085dc8cde9b0fa2d5ae59c9ad3c59095a7895b3cc491b5c9c93948d27a0a627d5da1c4c53215cf75c92f226414ce6ba2c8ea6449e823de3a7d608c11ae475ef4111d7bcc56a8f1236b93735d164c541485053ea7d9703))))
(k 8 14 0x96a3a9b098c3d214cbed6a0eb0b3ec4ec9b56c93bee1e56e3a1423ed6e2a43c9ac9d2d2c23ec5616995fcbc12ab526a90b14c77d82e90e4c69ab524ed128e4d4c749e9afb0c8d36b60a6bb1524c5355dd6eae25b4f25a9abee8e995fc6c456768588ecbd214d92d28c0c72786cbc4e9424d92b217d93b3edae24e8db4490bec4de3a992744bd1b7d85dcb5329511b9689921e5e136879da4e22c9b42e6eb55fb040f22b90e7d8a92a21c955d897bec4850ebb6283ee5a95608a314d0ae993eafd52cb))))))
(br 101
(br 100
(br 129
(k 9 16 0x12927294c8cf90b729c4654ef73d90d14e5a9171914e5ace529919f28122a25e5fa641e6965f92997a9ec61ae3e98a5b9f2a745e3623294afc89a5e94add167ba448a9f247422e3aa53e4a1c569214ea514950e2a52c5e52b1252294fa2dca9162a53e5164643f4c548a94f953d446b8b13e87f2446d538122bf2c63a2048aa5653670fa53c4c44d4394853c647ed3e47753384aa95231aea19fb153c84de9a10e6b5be47192471d0a735d4a91ca444d3735e3216e6bab4b1a188bab453afc910872cac5fb154585594e5ac6455c74468d78ca3aa57bd042568b29c539f6a20d73de5697c7421c9997a4f0da4853caca88a527e9b378c8fd2aa1ee93a1e863dca36bc64589ee918f793c76821acd70875ac342b50e4fd0c1ef27539f672c10bf29c9f93a16458a745c8aa1e8bd0c3b9af0b1233e94e14342a7c8d254a1a8e2e672969588714b17a79471fe868bba85193ea9d351d17e58a341769f8b9f487a3a2fcb18ba2cae86d26f170db0fa685f9630f11aa91b63aa7a88a6d2c2dcd7ab8b78fed729e96b51ae2ad4f4f45e364744393e43edf430951b43692b17378b128c5dafd1621d6a2545f9b54f191764f97e4bcb153c9c4fc2d8226e63116871bc18d1618cc151afc18d32b708d3148b2a4661e462a96a652cf6236b097f5352ca0cdcc6a722e1ec8cd069a16b1942d17568b5868852a46d8eaadef31)
(br 124
(k 8 13 0x48d0b14b54c5c45d6257e4685abc10eb5918a954c5bc8e2ebb08735ede35cfe05721c46d06868b0c543ad517ab854a172d08b2d6af235d89ba829cc8d2f57c548ea5a2dca7958458fe9506754916bf0fb5591e22d7e116bf2c56e73a1857a94792d4a722c50d3e45c5c29d2a50d7e63919411765395e14f3b45cf539476270f0ad14f97d362a45c3ed4628eaaad0b7a58b72a57ea1917286fb51d366211eb50de4fa9c6313953aaca18a398c5e3a1cc2b9434396e8b11e5b8a1a2d5343ad4a4aa298c5e5b1b)
(br 134
(k 9 14 0x1271179685195efb93c1c9684aaeca32be4f230b1a9cb19fcaf93943879437b812b63539472743c5a9173f4264db27b0abe462c6a704ad8d4e7328c2d4fb9cabe0e8124629b2743c43e9aaf7d883abcf78b889a8715136879297ec8d162ecbf14ea30fe55891a7d764550751cb45b8fd465768b2168ca2a838fb3d9aaaf3dee249c4a4bb8b9177e8a714ea32ec36abe4f2311796891a9c3c95efb93c1ec29108b7e83c8a757c9c45c3e9249e5215e3ee932722f2d8389ba5e21e469da2c22d2a56d24287173ed17298aac429c51a7e4e50e1e42c5a9fca1c3c2d45f96f42ece99a9aecb596a4ee2ea396822f43abc54bb0bf2c4b7a1c3d162a44594e5a85496a8f36d4c549162c4a98b8a905f54a3d6b432869da8def3122e49d323ee72588fd0e631c9d4e26c51a7c8aa1e21e7228e3228d497ea2d5a23c9b12743e72990a34788728e7281051ce68621c818ca2d6a11e53bdc53a2e7daec4fa1622e6f2662a7ba8c14e633f8bf10f235d843ac44eea6a73989f51c9d2ac1)
(k 9 16 0x14f0f1391335d87cbc87a4e55ac431543878a793c148da1e578a720e87a4e1fc4caee5b018292727caf35d0725a87c8c93a1e2aca78dcc5620c51f69751464a1c3c0fa995795129b0147a942646f4794e29c8ed74c61171941cc5eea9054e5ad729a9ea9e36264b527c828e6a79392713e770fe918e6d720a98a9e1e2d445a943eb0454aac8ca263987b54a9dee9516e2a51e12b4d3054e4f42a60b4310516f3d4f9054f54f232862dc50d62fd91a2c569524786b5b8b15588f24e98a9ea6738d86089533a3c8282ba14b617e4aa14c121a7c2562a54a96254bf42a2c2a51e5b91d2c556730ad90ca69fa15e865b4f85b93f433f51723878fd0737ea947eb04a1a327ec8c404c12c68715041d4e9a7ea264648d94393c7489cb4fd6092d8383f4d69124e9921e7ea4ea791a049b90620b27a187d41456d67939fb3d91a7c4555116319a99052c515a1907899154652940496a3223652b191aa55e11d416372b1194ac9c8a88727d4a2329560cb496a373103f5828b96c4c2bd0612d3064e874a92d464a0929b3bf51643c98c9c5fa0b4d3f498cb419cfa4b51b6284c4c633d6e4e7ecf53f235d862dbc91aa41af6f2b8d74b24627c8f4a952bb2ae24757628aba2d2d54c5435ca722a948a596aa460a0696fd29248e7a3f4d73142a67aa78952a60f5196858d24296974f4f435d0e5250cc52868b11a950e22a76f6b97e4788d53aa6631b131919f69e8919f69f5d844982fb4c54f2751857d4d430a5a9c40906afa99462de874d1297e92b50e322c52a50c8315347602536322c6528f54a9428d2b8c847cae3ac12320ad8ca1e85a189da8c93a33530b147947434a8398479b4c75308b5b91f432869d94aa354cc5ef17))))
(br 85
(br 104
(k 9 15 0x58c60a4c60a2a8ed0c296c27e91d3f58223aa72fec62348ad0460c14b10a58297f1da19cc2362e3b8915388ec156e16ef92571d24efb11a4ae3a60c14fe0a522f4d4d51a4f9f2fb11a54c144c54e0d6a92544f5214e63a9d286cd4fc8ccf1b0ee5b89cc8d4e09e85adca73985bd0d133f88f3ed1317e505392cc8c828cd414b211af9475054d89d3066a4c5153e5634333c3c42cee25656042d4b27b1cad061179aa3a82a248eb0487a1624f058ea945893d13e66a64b1a0a3a2828ec5e5315a18c14548dbe62650c9099b3519ab73f43f62e5ba4e4304fc9cfd13e8ece6ce1624fa3b273f4ee6b19a958ef0b91abc4a9274852b2571d4695511b0d4c486a632b24efb419271fa9ccec7ecac988cdaac6d264550f1f28aac4609154a92746afc528ee5051d9391b43d1b4b22a46df2cda189313a52da4a5a1e94860d0672772727ca3451e36fb89b1c49cd61dcb721e1619a9e91a93a454e1ac5899a2449d5fc2c9e1fa45d1a939274a616872dc43d2748a9ce62d48dc544756a58cc48e99a46d1d46be4fe555055a40d71d528a52765210ba0a7662771824154b27272505294e482cae9a50d397c8a3a568ed047ec3e628d6382ea9a7ca4435a425342a51f1d82a7aa511e35a54242c72fe3a48d629d059286c753435ce54a554506aa8ea726b91858cad39475f223abf1fab198a34cf03)
(br 125
(k 8 13 0x9087ca7e2b37057ce642335052c441abc85962318ee7328e1a28c5f963478b9212423060a63246485052c506af0c1829629a886b04fe4d616a34fc9c89883a184fa0c7c9213f98ec63e422ab18b858b5df34339c3c6b88298ca34f8d7908cd414a312621ebf35ce6579468d26a3060a9f2468a982b18b84a687177cc6c53486a333b96a4230482d364e4850f105a6c9d062428acec306c7272de8a8524a6524bf6393c2d464a52d146a3a9f3946e260b198c3ca0846c365230563271622b49c9628d335f31b0f90609f27385d8e5a20c2c54196a6273878cd93935139358fef98d91686c7)
(br 90
(k 8 14 0x13135c4c56e2471d6baa450c87b5e9a2be461ae992c6621fc670d71fc67a6c3c8e962414cd5b8b16bc6c98894a3b5105149cc69af754cac2660a50e3a28cf7a6846a3cd724f435290f1195451e6290f09347c9e871d60859314d729e46099204c7412468aa626ba34b14a91d21e5191328e3a455628f0b128e36d708ed351e98bdd531714643dee28caf3de524ac87c8c0ee93d453987b060a1214e42c51f5160c9c58a4689c3c28c60a4e9af78ec344e6564e64620d01a5896a621fe9e77262a1c5e3625aa0b3453895202cd2c4ce8d1263154e85921272a0c4cb125acd3f939578a6cad0b50ce6778793721c91a164c636771271751be4909314e9820b18588dbe4fe1b4a0a631d7ba3c274fe4adeeb72c85899b0b1fc5351798bdd0628cf7242a0a34990c590a6260be55b03)
(br 76
(k 8 12 0x10522acd2a43353f2114d416bb0d0a58294e7325690891a9df250cd78bc6c5b88689f62a9e4689869334335f2b720289a9cfe23b0d07766be47c90db1a9c50e624b50b1313c8b196d0df2d739c3ca08959d44aa7e4e2a4f95b8c148cf914c733b86b44c1dc9f319013991d404d7438babc20c8b9f30124e49e468d8f985a7cee45d232472122f1b6ba8c49c52adcc58e8c1868a54c52a2564ad1735e524760290a94499473154bdc2fe4e11e5fc9d8224ec1a091d23c2629d35a8e9f8b89f2b44f95b1b2629d304ee19b0b5b83c9627f13a628c5668fe9f0fe43c7f9a8b13364e9153941282a508ea3ceac126e2af1da0cc5ef03)
(br 83
(k 9 13 0x95959cc485052c458b353f2309f282588953369b2bb1862a049f18a6698c3153e4a96c589f26b99e4619c5b89c3c86a2e14a60a4e5630626f70b1959354f82346bac4cf238b88999b0f15a2151a6299b237cc6c8c8b147656262629bc428dad70da46a1a66a447e99a4699c2948d87a4e668cd9c8a518ac17ecac33522aa88d989053358b1b4987f236910c146cda85224869dc42a727c91b8aa3626c70b1316a22c452d34f24e885275823144353142ac4476629d05890d8296d0a2fd054eb053e0a53e5121bc6b4286b0d62f98a7946b1c3054a4ddf2589cc3c9627f569294c49cbe43f54a58848cca7f18c9c9ad1a2368d7cd24529355051a544c146df26d0c789962204546826d7b86d31c46d3c534d7275fc75222fc48b342967aa091db3846a9a9ccd69e182234db61535399b9ac3e55a4e89121562104915288e9b4a51eead2c51a2c52b310939b5828f0f94289b242511c51a26a8eb04f940b14cf03)
(k 9 15 0xb97b95f2b066c8d5e51a7c3052d8590b3155e1dc628c566b5e1ef909cd8d26519692324c5fa2158aa39d862a0c5298a7ea4e562c4f90f78ca167ea942b49352896a56fd44b1626c718e10f98a56c73c87cab4a522a98ac4ce295ee3dca39ef191ee9b23a51c2c51e6291a6e95bf5830315e63843a24c17b8c78d8f72626b98b1b518475fac7282f78983f53ea32bc8d8b12355f5b9183f696c716295bdc2a5627cc6c7b88f4c636a315e638a5c74315fb417b9f3131fa2a4fd8d94657c8c2623051f1d20a9f1fa2b4fd60ac68e2c43154a98c75ef033785784330433c6c62abe4652caf15e2bd064c4af39c3c3188d414e71b1124a90643d2746d3e43a1d6c2354b6395e2bc2bd062bce70f49c82c6e86182c7898296eb433145051a3ccc44890e2c5054fb0607470738d91d818a1c9c8d638f92c49f474a5a36d7519231131d14b01579acb0a866086b99cc1878d751941465315846bbf4505fb2b44c878f922583436390129e87abf3118ec507cdd47cda61e82d0e369306b11b3131512162ad315822344c58e4c56f1d0fd3167616e7e98b4b89a074152bdc8b17))))))
(br 106
(br 125
(k 8 11 0xf924648c479073e50f4b8baec2ec56976a38b8bb28c399462469f5d954518a34f9e61b271712c55109393cc53e27cbb0a35dd442a4bf23577318b8ad15266d452d1762b4bb5fcc5f31b26246551162a525e8da87314f85fcc62e29c5d97e22d6331868bb13156afc89a9df30f14d8c8b1988a8be47cce451cc636244989313888d51d0b48ab420c7398a0eb10989f33b42d46a9296a3931152f910b43a96a6bb968a750c2b48d4c51252a8e4ec7)
(br 95
(k 8 12 0x11d18f2d18e86c9c8d8bb0c65dcec99908a71167b97699868a1c3d1b0c6f70c6a32ee2e26a8ca368584598e86ad2aa24d767eac58f3105d99d1646cbb5390f4c83daec82946265769f14e4c8a78c96e8b908bb1fa8b10f4592157a9e1a1378c96e8b17615e165bcbb90a644cd060615b45c3c3f51621e93d6d3ebb1314d6ae87a3693c062f231764f9162ed278692149d41638b725afd8bc1c5194e2bca74a94111731117030bb98c6c5b853d7d1b2107145a2f2d5682b642af0c24859b1b10b57c3c235359089b20f2342e5a4d446cc636bb2362b4bb90c0d32f9)
(k 9 14 0x19a90c6d0324283aec48516b717657a074121a2bc4595ebb90a4e4c45199af90a22b4bb27d323155f31c8636a70a35696e5395e58496d044a9473111b22d4e254b92ea7d4f95f215d89aabc50e7b1b0adcf53f2780c5c10ebb81866ae48712390adc5d95ac718e90a0741458cd12356a2ca32568693117934c8e42bb29a91abc519213186328e7689b1d4e24f2b2064c642ad12152a622429f29caf91aec91a4f018b90318e31dfa90a068b0c7b79762c5fa177239088917657a96962952381c5d07190a5162936391e4842b4b92b8b150d8e8b2468192131e761f4bb31d042555b26abb9192181c5c9096226b035da653e14195a6a90a2ea513226626f91174d60245e422ee83235783e603394c45d96e24d3f2109f2dcc79d8f7a6a2c5695e2b516294ad246af37d044aa6a869f23347cc4ca248c7c98f3b5356b19a91a274131a9c1765395ef9a0a022ee62246af14ebb14f24e66d56469f90a643dd6e2bcc613e5292b51486060cd2bab6484cd255769f28290abc4aa9e4717468f748c47c0c5ba062c4b74f91d4853163858c0e827d14a2452a4ee4258863a25ee8b15222d62334a914398ac53e3b88f7ba645789f9e941545314a898c8e422a4a0c8c0dea92de62a1a956215e54d353b16f3126a0e642952b798d0def1741c3c4364e29c6297341406562a60614e5d96f4121f010a35c96e49d2d545015dc5c505765bc0d1208b8bae493a32b11190fac58baec809279089ec04bb8babc26c9d2a4b14589d11a5da7e2eb709ec5e022bc57a345491abb90a9e4618b1731c5462e45e82bb162a8a031b2832716e378a714e63a986f172792ed262dd062bcbb91c860f05)))
(br 88
(br 125
(k 8 14 0x60c35171ae8bbe420f634893eaf22e45e0ebb10b529824650b44e864ee0ec7107569073e4a96b95e1464f9ae41ced076384d5164f5f260c5c91c1d772115235d1741d7652d3722f4357885cc52d4ec96d0d8f151a25680f6993061a9107b57a0c1cca386ab4ee50cc1146ad2ee2e20c60a0ea314641d0d8e1762dc8c930ae595054d4992fa8c578b1c1cfe41ca551a0d3f271f21557ca652622c31cf67323227c8b98a2a22c4f98e6bcb5f2830f91f252c5ce62651745a4e870f12145d3526aa1be54610e26b4763c4c4d55a4d5ae31d76a3198a9454c10879abe44394c5298229c569765711a56a1df273a98771fc8b0d79a9bc2ee2e2edf28723245c96be6862eca949e6a9f9182a60f2114b3517611aad2ee522966b170ad9491721e5a264879abe5271b)
(br 90
(k 9 14 0x20f273dc198a9379311bd271b1824c4f920640d27afb051e1ee52d4513b4181dd491a0e715b866ca55e591020e28b90898a14479c55246df246d2768896abc7cd2c8b9531b262f7123a0a630307340d3a4c51e46cf740d361ef17519c423e0a24e2ec12cc74578671fcaf266262dca78183bb04990ef230ff034d9431518293313283034585062e4cc549d8a78b933312768b932f93984ccc42c9318dc8460c344644aae331a1c5c8b932f949c3c459314848b22a8ea0b53688f741c8390f919dc8aa4683a2e1a2bd0f7c84cc9c4154af724f079588aabc52c9c11d7cd46870f28623298a534352bde2e1ec47a622dc87a1a94f981a0c19d2a2465741d3645c8da4ed14991712707458711f486a067ca5442e2a81a4ed14389b096cc5063eaa421452974fa41c94a332338a2d6e49d0f46d0311b6891b8191b8bc5446e5223b1b988a9a665af947aec518a30a38dc5d022427b46cf712b3daed2a0a38b9314cc7448e429591b8bca5522473d22a9189b60d0491a2b2921652d0fa1899548c14acc606d7)
(br 95
(k 9 15 0x10f216c72427b8f785d4c939ee22cd12661f430fd6388d9fa8b236d1498a927c45e1e435177ba2c22e833e916c7a197c4e853c6c08582a7e36d11a303338b729cd115b17117219353f54f0f1193594e7ec0d1613ad1152689ed5e26a8b1317eb45270fd2653e435353f51668a1c4593f175dc8c50cfd465168e854aec5388b43c0c3f6624bd0e9d91346d4394b1e9e22c4a91950cfd45c0c13e4995e7d8590b50d1a22caf7eb1e8208b2be46fd0ada18aba2e463f4ad81ca496a623f606a1c762e434fd2547ea5215f0b0af22d0e8bbf6821c4a0bf4998e9f5a315152246bb4f91346d16868731fa54abc4a9237e952bb8b83993145c6c41a3aaf23a85a4e505fa45c7ea2d1abb6893b2969dc5c97a6249d159db4449e167ed058f0724e5d83eaec9f2320fa4e977534da2e420ad43d2a3b93ea709d1f5367ea2e1a2468990f0ad49bde871905dab66a44d438e9c49a895a0bf62e08ba56867310e45c4c4a88b4e90f474fa936393713790a3b5128693a5e4be3b491198ecc42b54e4c843ab49d3f517350878588f14e912547d0fa877e88e9f5374181b0443e1a2bc4ca2f0f22ebb9688b31c8da1e29e069b116b708bcb4e24caa463a3687a070b3e88b1cc45d0d0b1295552d45add5a2a47315a1bc938e873456aa8b0e62648badc9345c3c46d1d43e2eaf1433993b4191749b1c4393246da244d238baec39917264de2ecae43c0d1af9)
(br 130
(k 8 13 0x2dca922e8d25a45d1b611ee0413e9bd523456e1068b29c43d1ea19af170a723e1e41b451a852325b84f9ae58577214c81072145adc4861e9f10e6bc0e9e15f214656123a1f53e6bc6d4e0835b94f0f09d418f20fa8552a7c87a0651b5c3790e4faee2e29d030cd4fc6c53887a356e8b24e4396ebb0cd1f642af68c8c0df1363a1a48ca331cbb8b88314e3454b49906c707d24d1a41aec5788d45d772390845c49b446622eb7919ae8d0d1aa92b13f513e9ae6f8d8a709f9092986a642aa83668af515295461ad193c1c13f198684d0a0c0d3642c748c84fc65514ac34dec1)
(k 9 15 0x3f454c6c8ec9c458a716e8b7c9462547e9210e2f95ba2d76132d721e074f08b908fd4acd70a23e9ae9981d04476061f49b24e7ea06875db4451a560ce8b2bc7ca1d7640d1b6bc5c4ec876385dc8503242b713ba588ed2e624ed298ab1c4558e90a07414592911663cec81a1c8195f2353943286a09214b66a3dc8b1fa37d44a1a4e3aa514616e8b5d95f238b8c740cf7206fd0f740d4a40c63cee2a2bcb791a2c63a4e08b56d0dee40cbb175a0bf6464852711dba95b03286f728622d1efd52c5d0719116539a229cd1af84794e8b21a9092353a7c24e62c724698b46762b4909a2819fc48e426889981a6c40c8ab45330b2061172324e2e4c52368bf68224d030fd4594e24e2ea50a77e95ac1093cec45977171363ba653e45d4f239a89b05731d1613e7f26d4e27da33b1a2752162b8f60faa1c0d3e49a65177c88b0fd98b4490a627ca8226293538a53e489a067b14f2368d7ca08952a54e1cda207ed04fa46cfd53a4d8e071254de2b8bec724268915a0adc898fd91a9d173b1a28a8958985ba2c9534646525410a73dcc515819031cc399bc549167b0733b916b717639b45f29916e23c5ba2cf9818a0a9c5ba2e46287151439a88f2eaa8d0e3aa523a4f51da1be527174689db4410a9f68916819d45064648d0398885cb5f2992064c50d91c5c31e627ca8245857c8c146eb3108b9dc543abe5a2234a948c9a8938ea94a0c54236ea1271da88671e48b9ebe62e45427cf235c9f4e9167bcc44f9ae35cf245be5334312345895a06639be8205f3dcea3dc4793e63a74a331689418bbf5070f)))))
(br 82
(br 90
(k 9 15 0x16e49c5dade030511e6b90621e5b9074da893d2660252d0f0879469a4ca4ca6a0e62f70594285da1c46ea6d74d86bc1632164bb11d429328935d6e1ee22d77674c42471d51b5d53212025051d6084cc742ecd7909ee695b842ac3214682334da98f743c80a56a1c9e823dc4794e51c9e3a6308f35d468d086538837badd0244c4051f0515350e32459192dd0629b1d49bdc24c98bde3a29652e36576ba8d531708f4845ba1629a417bcc5065045396f315d91328260c145742c476825348323285c7662f726259d554c4bb90931131a585ba6cac98a0deeb72c929272a6c64458a3adf0523af72c88b28c85bdd034123a8590b9c88ea2c415366d20632c10b722ca19437b98eba0c6a33dcb23dcda0851b69af754cc443c8eaa68b4d87bc755246d6f216bc0c43e2619d1755d460ce87a065da354e2be6345c4cc2d5e2065d8992ec8485977135b881a0c52e5b0125a2352d989f6bb43be48293a21d824148288b5b9645345b94f3d8299e36116b710e8381823cba5454182adc2ea0aa787897a3c872b6b742d5e24e97c0450e5650e1e25e8549e0341059a0c8452e9a41ca485a5687cc5eed1)
(br 125
(k 8 14 0x18a54b5c53835e4319234a94589f18a54b5d462429f1f290ab494a6a7ca42c533c6c15aa739842e6a9f51c9c4aa4213531a9e2629c9f2d8a7398a735c126d790a2f19234a945c3c21e637c86f1539099d5254d162548b26a4a91b315357c98d4e4b51b22c8dbe50e246465618bcb50f26b1b09ad3d538bc844166a90c9d3ebb10593893ce489d85522a6a0aed0f8b92f25aa922ac510e8ba35f24e50b68815a877c93ec522e27c30ab4ae116ad538adaa68b27caf92345eb64e483a5aa6955da344f976a990abc22f2110e3e6424b53982c6d4331885cb529079879432bcc18a9472ee5b4b414569772139816d1a4d53931a9c485392972d46d76870de2b456cd4c62b4a9aed1a8b898629bc96a36329273c98c8d1274855a628484c2ad4695c4b6961bc8d53e361232d1e64ebb25a4b67693c2d46c7)
(br 130
(k 9 14 0x8b1aea703052a4d606bb53895578a71f58e6305db5e421aea78186ba9c7d63a6c0f6a7818a71f58ec514e182a7182544c128c5c1f4a74de4e4de0687d04c62428da1e29e46bb14e3ec0d369f256819034c89f24281add162bc93206b711e6924e1534d2161e81a7e2e21e8187b7badc7b94d93abda283202539a244e8245cd15053e207410c181a7c11e40b06071d14145c5d9ef5d36a3a478c8909ee8b34443cf7958a71ee45926d79091d68a06c120659ca74faed3618e579ac8d8938791d7ba3c579767d548af2ec30526c70a38bbdc5498e48d3ea0c3c639ee878c717651a7e762ecaf91c84a6aa290840c65214758303629bc549514858e05990a02b912390add1621e21e9f5d9ef2b0bb83c84878c50fabb0c29395a26c716e0df6735d7703a090f46c8790f80cac5d92691c84236bb9092689b1c1b41f656bba0a4303538d72c21af5350d03a690b5114735e9612a615d91d143a5cadee50e4e5d61e1766381d042ee76a090ab0c84152f728691c3e9a246b7116b942c062e22c479ee8511624250d2f9ec3c0cf4991c6d03106f742adc48449c6d3e8785d8eb1da28d)
(k 9 15 0x4faec8192140d5a41d76206ad2ed0e10ef94856e8b043be49f518f922b5b1157cc2d5e242484fa9f26a7ea2d7635cb71ae1f48b5da1e074124226a90ab5164d4951274ac8418ede8aa36f95d88da2af95785d949534cf4181a9c0ced78190140d161014fab42bb5d4615aa6c055e4c4b0c850112a4596f291039ea5af924e254d7968957ed0449cfda09274b662456034d5dc5c2422145d45ade3610eb781b44579ee4ad130d77ea433b6386baee064a4f715a5da1cb70de4a696c7206d711352ca594989c558e7ba4228e5da1cf78187bc0daf414582bcbb4a9ef2b057a1eaa9898b210679d9262428ab1626c725222cc73de9b0353840c0c7ea0713151a688b546069691d08151b5dfb4b283211faa18932974340e9af78b8af3dc2dcd7a5a062bcb735e4214d37cac5bc0dee8b1fa8186ba8cbb40c6ba2cafa589f5064228c50440d356e45172578c57ea066f7bc5d07191ae5789d22d172bc5d98ab708b5db5e421322e6832b4848ea82a1c5c4f662d17b8a0b1ca0c84d10909469e31c24d8e4853e511126b98e820739dadda22bd1b126f78b9744869e14344d8f3b18e8231da25345795af917657d062e9546853cc417731404fa53a7cae95d968498a35d98b1c8c8c729e9f15d3493228a9e63031264f53f1715148463cc6ba4c881cc44be9a5358ec553848d4e579268d24248d43b3a7e2f350fd8b96f265171f606485175792145c53977036b92f1773d40d3b26a7e87d8193da1c5d3e1cc499168bd0c45c63539370344d8f411136394e0bb6bd04a73186ba2cea0bb4d98aa7176d74c89350c41926c58bbe4f30f))))
(br 91
(br 90
(k 9 14 0x2890f031031726243c81bdd36d121a48e4240d0d0e3214587bcc42cc85521ef2b20c26e46bb6890d40c5393935d3b231066bc1d03291a2484a917ed194921344bf3dc49d1b68a4e2e21e7bc343de63031165d94e499317bc5c2797e4c6be949074c62f211262348953936d13487bd3427445a9cc72324e57c1d031d081afcf7989178088924c8322cf717e7ba6c22d7622e2a24eb74b9088ba1a42e06152837bcc69a4c498aa440dae8111646e0e91c865210f35d165d8837bc5c6b8ad2ecd7459ef03a0a642061a688a713641a3af78192128317344049c3cf7a1d062e50606475a34d448bb04ca0c9395c9c49c6c5dc4e0e207394a481d8487a2f01296a2a522a4995dc845351a46cbb4d94ed191c1445e1e29b0f2634b8d92319a44d0b0f15b0328a334879c8bf98c6d4e1294590fa8c4c3991e2b516bf11e81a1ecd548819772110f40d1abf12352d76874d95e43caf0a1aaa98c6ce64b51b3f95e14b449cc5d2626d45ab466a068308725b31316422828b8994166aed32f9)
(k 9 15 0x2068b13154c5def1d19af9090be52d6688b345ee9908b1a2892157222c4f9f4534ead154845a067bc7487a069f4cc1495a424850335e823dd1329a4dd0f0353831ca97bd342b4a6aa5ef318b917534a68d1485032bef928893207413e62e13168d054d3e5325d03469663a2463c568229cd112717265f2cd8782a5331d0875dbe42ed2990846d4e2b5172915a8721e4588b3346b21d76997cd3c2648b90857a1c57a65f2116871ae3eb3607410b6578cd4588619c87a2d4e22cd633454ca445d04418d643be577170d619d9a1525d9ac4fb36361326b21c81b3516d1918a940cd1282908732ec5dd362e81839a647b833a4c738dd35a2891a21772b1a327418c72ec11e36d1498c789c1c54845c869e25b2124ea6c062e46c6706b4caec25f498d9215261e59e068b68c8e0a8d046a9d524a491c15162628b4c90f3dc4c9317ba2e1a13e80a3b1b1438a95b91c3c47552f78b88d21e852528ea448e885828f70fd91a2c8e9cd1aa909190c9343d167ba65a214e6706753a2c34652117414691b22d331504594ead11653a763a45c56d04d14685b0c69d22cf74ccc60629c81848b3516990998790f3e90343d1aa90539ce3629e0644d4315598a5a97c6d0345ab5f2bf))
(k 8 11 0xa71175194145e06ad1328babc688d1858872bd8abb15a4a896aa4af6689ab34af12ac126a202cd40ceead3c9212b4af2ec48503569e495202548c523d7657b351b0f1764ed21638951532f4861e2352115a629532f8dbec8aa46a1845e5a90ced235d92f48430441aa676183151f4fba1cb58e18e933ed0b48c6391625ac722d5343878549165dc8c23576931438ba8e361555398f2f11a54a174f25e459328bd0c8aa2e19d4e85cde06bf)))))))
(br 107
(br 85
(k 9 14 0x5d96b231925d91522b3363bec46422d9a7bc2d9223490a2c2551a33616f95d90b28c468cd3dc6785ccd8e1174b095958c9335f28bccc64a2e2c4c50e642d16bf28258b35f30f122389293e56129731998792fccd256820e70b117151313892b0f21e8accdf6c7a1ab47c96a8b8f923ad12165a94d8b9a253c8e1e48d0f1f32d053be4d1919051f33d23657395dadc2352a668468a5a0c5c4c65aa927a4345319d1a8b1174751ad1998326562fe3a8b2564ac932924ad0d8f410cd958bf3261b3323e8a84e91abf8eb4616fd068b166a1524fcad1720ad1a6894c5e2a26a22a5894d8efb10514b4163a589ceb7170e2808cd414c612b294d45fc74b11130539b468619a4d57ec7345212725948ba1645cc746d36625463a1eea59ac3c176669632b4d51e2629511558d2521569351525d99a58d25214ccb49491558866d352995a42242a59abee6626466a7c318a93b93f2111a3346290b2c49f669ccbb4cb44a18859e8a94d53e4145dcd42dce729468a9149669773558c5e46252fb2467dcd45496e6293516b1d988b53ee47211515242fd2c62d3cd69987daa44791a955dc5d471b)
(br 93
(k 9 15 0x142232677dc8482a6625446aa6464056a2a4c73e5f6a316a828a7133012561e133057d82a50b0f26a2b53590bee6642c4d90e4caa6462424ac8c544de4cc16062668ba34b512afb51c6c4990625685a4c834a921216f931d2e08ed2d46a95a91b8289945d2d22e951465aaa646254a906351b1c10f0b96be44195f4a8f95485f62c85f7070a7828a99f72112681c15161469715390a84fb7c89b25c9aa16a1414a0a0a909f285bed2ac118e2070f9e94646c41c5c5091a46e6a1ee830f4abf43089342c3ea1733106fb13385819d0638ca51ad121642d0611b2b25a2367efb4988ba172d9189fa569b42e6695121918419273f7d8b516a7328c9322e8317e5a9c65aa98388728c479234db44378992157e214990be8f5a89928c8f46aa40e6871ec60a6d7e1ed4217c7b5a891a067b46a5636b111614f9f94d8baa4d1918cd2c4669631912368a730581833606a719a40e0a8b1178090322e53a032343845d0645e0253c8d4626562a91622733f1631b9188fa47032471b82b451a14f052464ac96a7b231b5328bbe4234f951aa4a08998e9624a5411238dcf60ad150890d4c8301c6472943845d3f41c8d4620d62a911b8291b58b449c8a0ca51914682ce67e41483459238dc0d6ab7)
(br 125
(k 9 13 0x83ccca32fc9988ad0cc551b0496899c554690b1c4d85492e990fe4bab448552a362829e32630fe4852e87a4c8d8f93c93346ca790a0a2730f46c338fe45c54974aa6c3162a26e420634d98b157ca8d8215a839538da0a6322e18a54c1e424b432b062a15e361823291b150ca3cc8666a363a946698e4fd330e70f27e7ca8e5e09399a7e971f254a8c908719684a4ae8d2a546c78393343c12a5b878ad4ba4c409194f92d485157c91963a8d822467f0f6689827319a0e2469532914a3dcd58ea38dac41831599856afc2630d27298be55a435829b8786692a8b11525517430958a9070722a99b058e13e63d0c53c648a8c6a912a264ad548ad63a6e3618294c343f98e5492a7c854cfc31ca99fca49fa1b3383833b1c7c96a595533f9c8a098e50df2ad0bfa69238cc3583152525244695b296385451b2907fa1953318bc6d46c9)
(br 129
(k 9 17 0xc109b26a9ba2d82bf0a72b49ebf48ca0aa362853ab48ba0aa3639374149a94b7ea9c878f7256a78c91d286c582a4c0fa4cb152e5aa8c4cc29cf61fa6128d0f4b11dabc848cbdd2e484f75094d29d6a14f1923290d749d2369cc760a9b60a945f885afc2d4e2a30a492b41378fa4c8955a85f9f4992d6869b608b5132d10a53060a9196aa38dac44dc8cbdd5a20ac119afd539294c485b0445666fd2631b5f898a5499ac42c4955ac6c56850a82ad438975fbf43e83c96349528872c55a2c5055a8b14154e2b50d4ab05362d43de6e8b22a8e840ad4a5a6e8b8c915464254b5a6c345ac7536c11164751960818d4e45ab4ce16a45ab686264a72d452e2a8ea328b54ce48a93b8b932204a953894cdcbf4591547c9bc651d60bf4476629c83f92335c5c5fa669248d054a8a492a5496c54c8d4f1b51b241424e952369437c9831718254a9c60b44b61a24693f3060a45529345625b9d894a645fb4616284a698305958b529c3e96a53cec1831f5a94e7b1394a48ea525f5a9232a54f1b5191f42c5f95c274c15fd248317ea092247d4647c5fd2582990fa39929414da15c5b20a6d0b160d74e241ad42d50e58a0a544a4c6ca09f282a3ac15fb44688d158864a0546a74d8539a252c148ea528292b20b3f43c47529c5a574b539195049ec142bca466c2e6eb50cd5687f42e6e23a4a62e7f42ce24dd053349b88d9886d1ee5295d2d4ec915a11a7cca49a2867cca457687313888c94b546530b9bafc9099a20a66d2cfe252cd4154e4c529264cd85a0d16b7)
(k 8 12 0x162a9314c716262c8c31d62a103e94ec758846c5d6f05101919054a4b12964224294d2ca1c8e2eb50a70712dad696264b529e460b6a763905083d265a296534b2924a5024a8a6a7a6b54c8e2ec905f4c9054a62e4cc29a862b91517d0135c5d92bf1ee17f0f7c8a563858ad48d9eebf6883c8994ab244cac4e616f0f3dd061f30f3dc54a367ba6486ad4609ee12aa5264b18db464618a638791f263a1cf712e9560a94569f2638f94365e264c12b52a5fb241c60e569324ac9f60ac6661625fccc465825fbdc14ac108b4392d4caddf30f04650f8092ac15287d094cce5b0758b1d270b)))))
(br 99
(br 125
(br 106
(k 8 15 0x266b125a46d0b99afc4a88738a66ad236416669b09fa689b82aec5f95a46d4e2671f20b1b4d92d13526aa748a631b086c1d7e66853a460b335d98c544f99a8a9a868b8c8bf988a6c350520b1f99813f4d86a0b079389b2841633341d42569054d9075d9c44153749286b58a52b44f94abba68bb83a565a732365391b439434cca1cb42727cab4639ac6d160a1306731b0ad2ed4a295832d4dc4c989058fa2619a89cd419aa733a8629cf7194c61e19a898ce21f3347cf645e0ea911947cf68387b66a26ad087a33434b8f683ac65a830182959fd344a9073b0c5b794f3594b53d771704d91a95a69f31f2722b4bb52850ce583139689d30486885a1a9160b1453662505514c51a54a548ca1a15a7b224aa4e81561ac960a9e4e4b45269b394c48b90e3d8cd2ecad102a731cd636a3)
(br 96
(k 8 12 0x6295aa31439689cab4c551a4213a56ce6264cc26e729d3160aab053d366226e5a4643ac2c0fe9a9b4a84d91b4e666631ce4225a7304fb164333828a0c650b1059ca6ca0899d050b9caae2642c8ca16ad20a4ec7956a6c25b4948b1546a50fa42c4cc45d0d3aab5f844e8343113a1aac8ca82a356ac444e722844aa26ada188cc14bf2b63644ca1149a6afc22d7e89ab5562fc954144e55a86c4d3614993a329509b9989f1ec5593c349c8a744d1213685cc5394aab546c9)
(br 131
(k 8 12 0x13a1c55a62a8c4fe2f2125a262ad4a8754a42eefa506da852a64cd5331ab642142bb2669b2667b828bb314ad09b56a5421653408a0cb4ad90ae546a5129859761c4bb09542d16ad3989095246a1498a2a145179081f67f218288d2aa9d949432e65a71115a19412435593ab506129858e2b9046c3522a724259662083b8d0e5248682ad51ac4999434545250d5f90d829655b52b334d8152b194c348299a2c4cd56c9c5899b15418a12548b8baa729594850a562a8d095948831277ca9c9598ab49cb34988952365223498a72a4a9a9593c3546c9)
(k 9 14 0xc92944f976b1286224a518af94e99aab1362348b2c2a9a6d4a0ba8b589294d49abe557130a16485dae54a4151324266b1489a8556630f6448897c94a29d622248d18af929eb29f246a94b15d85fbe427572286f95fcd43e58b4d4f894a329525229e9a8d093a9e928cb35922162625f468afa869d0ce5355f2788b114be8d7caac9697607b2d27572a504ad345086353be51a2bc958693f2241ed5246a9d9ac99ca8c27eaa9c5461c4a122628d1633a342164eccd9a23eaa9c54653c8b29e6789be55609139a5418ea699c8422c9b2aca626c4894f50aaccf132325c91942c8d89a8d4a22c9513f50b343389b5786745c4c2be1a49df29fa8d9212d38afc8aa262fc9544d1a20c49d1538afc38b3450667137caac22ca35c82ac8f194c449d0f456ce26ca3a5d052a4a4f9171949154d5397ca8452e5a18c3baae674189a943d9f227e89ce43694b29509290f98992b15a083890614c8b4add662c904acb4e614d139988589539a272d28298a531510e1f3135583894e5333458f92e5135191915c8712d4fe327b4544c5294552d38927454fef941ac686484a30f6255354851a334a30cd38d0c53d39a18b0d0e6b137caac318aa8a72e6a663909464a44a53550be452d539a94f94c8626a5252369f20f99ca53135084aafc4a8f953a8e62c9033459564c5214a41c686f91763d95735298f92873551ac636ad))))
(br 85
(k 9 15 0xad28c62943569fa8304ce86ad146c560862c6462d05fb131fa127136090350c6b182938d8f93045f51afc21c7ca4ca38d87cab42864758b3351b044b63a9a8893de82fd8994c31582504c57e83da37031fa83569351f262a8c2752da0a36ad26a588c52863a07752a2aa112e4486728d4a40b1682fd8982862f15146f90f94754699cc49994649d338193110b338db0428d0344e82fd5f9bc7e98233485ccc589cd5a4182748d7ca8c8abf44ea2a42b0411a918a83fd0df24e4c13342c942a53b83f9fb1d2ba28e830b216c90a38aac446e6a43d41a1be44b8f94850d0ff418aa34bead8988d3e42362b0b08ac4e16c10955768689bf44ceb6454f9898c11f28bc548a9f2cda1c6d7e8b2422359a46e0a224cd1398ea94117419ca36264752b23b1311d2c662bf17e19a8395a27417e89b1dd214141031d1358dbe53abf1f22723bc3e3a4760a3f5691fa294758e9de831360b449989099c8cbde0689927232f70cf0523295833c7c3160b2b3b895c164f4d2827ca3b136088f97e2c4f62331f2825899b2b33c0ca09398e852ce4cf137e92b47c42a6c42b148d26251e3e3248299e5629a46c644285fcc51ac5a7c0c33858d54c5428f93f44890a2158b1d60a4c2149d3f4adaa8fd26a7ca15421fc8562850c74f93b8529f28518aad46c4e36a7)
(br 93
(k 9 14 0x2844b9429b232a725a4b51a26d431302b4df135291f0df1319a44d1aa764a8c29e1e5f90520a9b0a7a850a23437a855b1309098d138789f82a9d4a05f509a31326222d5abf5891326c4ce2a98afc5f8cd1f28f9422fe628d53a8d931b1424d94e5049a88b19e82a1898970a5508a0cb52f1303dcc65622d2d4562683226207298a90398afd6220ca0852cb62f1326c94897968b128682bf086a34e23351328d42a764bf44ed7e44c51a269712689a2e1361ed8a979994f055284f92e51926459273f49341a843d81cd1a86b450b0513b49896cee261268d2a50b99afd6220c86afc9b146299063f44a52da8a8230a357f1722625c8326c2553e85afe667d11328c9998d1a4ac46953333da9d9307089a0d1a474f92c50322e4594145e5b134b9070752965b132268d11351a0d8a41c41cb129b0595a0c326768e92d9483ac752d1b521a0c4c4060e5052b4184ba0f2d89c5d424048e8ce9692d8392d7ec4c282a5326268b4d89b046ce507130a124e8383c15a2b723e8391314122c8d45e5689a0e32276a69ec96916b744e1e0a982c1c46c4c899055490544d46836289741499b2441cc941666414c989a2d3644c31c6c4a88d46d9a89c3c999336691b51a26c915227d222a483a451b0553881a667128c4c4d24c592a70414a6c599a064cc7d25a971179683e97e37313e54610d83ccc98c6d4e9110d1471f4b9335060e28e629510108b28cc462d052199848d4d27438f91f3611f32123615fba946673120689a5b4146ab4999339893383ac57ed5)
(br 129
(k 8 12 0x3052aa12e4689aa5ba0c295fa1dcb160860a85aa5bc4c0f64b906b113158c3dfa46cb10b195c3c1b58b0560a9c216977e889a361f686b16083788dc4cfac16aafc20cc220cfa2767d0d717183050c2378359bd5ac98993b46d0521a1ed5a46d9a0f34b2273b117a7c6d1ac9538859f24749f60b541bca79890b4b91d0a746cc5f224485a5582c95fa8c0f229626c95684ad1387a9456b258230456a0c294c960a5432464a9582294c95691f3dd6f13089b255a12a4397e89b258244d052fdab333e83060a3061ea511a7e87e9e51b568ad0c63d9f582c9538a194282b0414d7bcad1f82adda29b)
(br 133
(k 8 13 0x9512a7310e648973256f13056a84c91aa5b992971ee4a90f0f2fe8610ec112ead3544badc6095a5bb26268b2865fb4411350ab4c10f75698295c3d4a2fdaa41d4b25295253132523061abf64ccc6a8c12dc3061f3334536142c112eb7354505826ac66260a6b912a89a84a58a1252b94bcce0e1a227d1d839fa60ac44c54940460c4e66d55fa4c47d1316307a585f1ab13378949290be75a0c1d1f086ab56214c6b23a8095aa53ec4d2e11589d0632129504df070df131160ea949ad412831337ab425214b2989d2d169b6494125244e762273b21b299993b4a516c911399b557ea3)
(k 9 16 0x47d07046a9ed553c646094a294c18f8c52c49f13653a34a11426f83c140dead06b8ba560e4d8469bc568817e91a6687b54d3c7cc7d4ec90912050113e3dcc448a0245e4ec122ef96a8988a950e9333098a54f6408f946a9c4694f50a8698c5d92bf14146a3a588c16a8c5126319acb714256ac42b54a2b5633b4b88ba348e95ab1182d508b9ad5a15b3b4ba96322dc5bc1c2d92ec12022de3a3058aa58288b4ec90be57e15a6b0549bcd73312d10796ab4d625a569ae771718222a455fa6f20d5a3e57e8b15a508815493b7e8868f9508c73b46a9d921430f1fa2731b82a1e8528c4e51da09014752e1433b04b543393de82878792d50454666a0c744ccb28e9433982b0450448676798780f23698c61272a1a0e8ba5d05424b5411419fa5a21d8222d3350ce52ead20a1267bc3c568ea1d63a7cd2ca5a347b9468323e9712e8ba088328443a34f7415a2b704adfb4b15b4fcc15090739106a78c8a90b729e9654c1cc1829213e429d2643b057ed50d54692d0eb154e55a5c422b4935cedfa4b444bf4305024a9f3393e852c7441ca330a346a9827d07ca8541b29493e672ad161569aa355830d998a503eb054a468a94e5aa6353b253713))))))
(br 95
(br 125
(k 9 14 0x10718258c5352ac15d94320e4ca544e896a1a9507a9d60d254727093568979369360c3c22cbb918875351739856cc53524e49e0e7518aa1a4f17498a48ad3169a535332745d471b1278690f8b9277c849e2e86d345049f484d14364f05039d0e4ef9609274844688b3d851c9d3f3526a8292304f17e531546c5c4b45d9533150e2e2ecad14951a7e4ef98daac7c92e21b331f30f458af13e9743c484f945ab65e49c265270f21e9390f49df249e2f436089f48c22d5b213442b4bb91a2a60c5c2ec994693108b24d33354e89312699136c1968bb1353891a7356be63624caf122569274f9cc4851b4f92913260cb51b4552242d5a8b13e2ca94c36662435b50442983499191b21b3349d26bb83ac487a4e17651c9d8283891cf458ca450d534587115aa9234e623547318d858a5443d1651cbc49d764543cc9d4657c1c9893187841d2a9b1074a94f319982925551a564ec18685d84a86353c3547270bb4a94628d1a14ea356c6ca1a37157cb242334d4c61e24e5dcc63643c608c14c636192a793a8c46e6a4c4970c6c14a91b43c91c9d3ebb8b8c125c609234ba0ebb1764592f331821e4c14b87b13e970a72acc42653e0aaa764b054618c58a6241cb92c6a2215829f5dc9ca698222c97126c18c8bb29e630f868a32468baec45d0b216950c6a75191715a5198c3891a4c90d41d1f4aa7d77271365694609fa4c9d515d8a72845dd466a13256d5429d1a4d55abb98c6c5094e8593544d7610e9396431447a366d439333549c3df2d5)
(k 8 14 0xad43d01469624f88d27cdb1714e4c885a6a422144669a818bb044f51912b418bbf44cd3e13d99c8cc190880a623f53e58c8c4c53ec18b845cbf310c93562f2322e4d53ec151c6c1176aa2c7e9aa9b2ae460d531a6c1de2eab60c4c3f55646c4dd564c532fd4f8fd116d523a94a334d04a55ab1326866a9297ecc44c95a4663a6491d4653ec18683f563314a5a30b0c99884d9172915a22d93312868f91d465412832934646116ad47445b26634d5b8ad14e2fc7445b2498c8e362170d45d1f0fa45a9226e831d484a089b90c8daa23ad510d4895a42d2ac90d68589f2b51d8da4c4993e44cee4dcde474429234d5389f24532ab2428684ccc4abd05338ea6d8303))
(k 0 0 0x0)))))))
(br 107
(br 124
(br 131
(br 99
(k 8 12 0x1214b5f63eccb37c5c4690f8190f65a4c494de41526998fb1bc688d146892d2cfa9396c2c415a6494cb1973b49894b4c196b194cb4928659bc37accd396c161606f90a5afb8ba941bc82b4d2617e933ee2e4941630d49ccc4ccb334c933e8b334cde296938bcb616c913b1259db26064153312749cb61612751a0699c950b14390a07177da7c69826d4a9d7d89fbec9fb4d461214b686fb08f96c2d6242e0ac3)
(br 134
(k 8 15 0xc91a284a1e3464f230939d9058b89913327918424d146c8d6ebb14b1624cb455e126b1292a5a644cb4576324599769920a5fb464e3052315ec999c2c8b81fcafa5b261248c4f91757b266624d23246b787b2c91a7e31666146c109351afe4e1272b4bd2343c24ea2304bb2be1733071548bb0934b9473b17717a8849a5ca5abcbb85cb420e164f427ca318d825f9774991860cbd0b49c9d6213f27049a7e4e7f20a8babc20aa6a7693292a6a7e4ea364bec20c97968971465dbee7e29f23326662c4bb314b712a5f92d58aa61ec3031a455e21295599333ed521464cd0f12943cfce2a96184fd86a920a4593f61a756ed3)
(br 148
(k 8 13 0x96b4c7d95b69b14ba87d9a6993685d2665a0f296c8c3fbec9fb4caebb056bee66818bb9686f1672d6993357b2c344bb85996216bb32e0a49d035f832d47571173465a84aed3327b030575dc9e461270313357b2c545214b62e8585d22e8d2b526bb7dac442d2e2ec42e5a4ea5e464fc91aee0a2128f40c4b8a5518529b5773f7d87da47035f817c8f4a9235fa8438838cb52aa924240e3a1bc8f96a94264a3409a21c552207235fa75a6c302665a849fc90abc3fc0c4f457a357727918cb12396aed3f217278284dc0d7e2b6a129ea911ab789e9948d5485054997c2e5aa5256ad916134714c92b4fd8692a75a6b7)
(k 9 15 0x5b493a7292d3410ed3608af658485f681afc82b2d622cc415177d996af28cd364845c3ccb12522d7f03242d35b8c93ec22e06bf246d30d34aa030f61cf493a1e6590f61861c3c26d6245cc351b245187f499164dafe0614ad125e4e4a15ba64878de4fd7ec369c741054dc85622fd0f3256ecd2164ce2e2670b0fb030c3368bf324c33ebec5094a294da30cb73eb4e4a039a4e3a2de4abf20a5fc2c15ec92fe4afb0fb81a1ec305bd364e0fac913952b0c2869a528873eade4a24c52d32b717e95b0e3ad3a9a3c09937cbda662881a1d0528c85926828165372543b4d8207b93c8c878438de9b91c0c48d3648d4615e4ba0639afd26fb05fc964e24e5b0b5890310b59c8d05141415066284ed2351c9c49c0d7efb4f94b4ac4164f0b21e22e8b5fc0c358fa22c45d0481c950e4ac8f125a5a16959bc06b56d0b93a06c27d25685a2e0a4c52125ea9c952322c90cac5ad4196c2d32d35b87dcfc91ccc918a0c8419ebe54c95f7031f61063c97e991f687416a70f16e5f933475214b4ea23c9fa46bf4c899c944fea72148d0e4ad3f82b4d869d))))
(br 125
(br 101
(k 8 14 0x40c34e771502bd633394c2c2bc9f99a0723034d3ec78584fcce1a4a606163332670d07f40d632904fcb562c78ad1c99a062ad8e45481ac42a606c33f885c946195640cc758c551e4351542c14a18d2ac18aa42d322a908c52a6470320a2c62a4ee42c74f899a7c84a428a91599aac3366669c2d5f3721286857c2c2455a27d5e608af58c366615257c2c57c250d69cbc23c47aecafa5850d4b2121654cb58e1bc469528f11e4c58e9f81c5c2c4c785869916934365e18f4321a938b825d4a5496337619412c43367659c37ac4a1b36172d073a1c5c15c93a1c85570f)
(br 96
(k 9 14 0x731fc3fa9487a5ea725eaf22e49e2a41434e0aa522a8b8b1859f49385fa4e2e85ab64a25e69a4cc342c2965b0f10b96c5ea68f0a3318af2469b378af4bc1927d58a04528a50e6b128cfa294da0e6b12555a8f49856d0ca34bc29a5e51a049991545e0693909455a68f4f84dc550b40ca1a9b0f29a96831a564a90b4c1fcba063afc55173ea8d87370c31274f9867518a998492f30e1e25f2d069a7e4f25858a54b4818a393c962e1bc6992f628d337a941b4699654a931433f98a12e831ccb0906a3938a19c4a1b160669a7c819a6c382a7456905529620a356c94b128651a962e4942fca39dc54a1c8450d3334e4a93c2c4868650d0651c5d3e14b43121535059ba168bc94415174e91752cb586c712623ca34f90f4565620ca310a82a4c58a0a499a6255469f0d34988ba5546c993861992951279da8c1469f28e9393c16721166309999a4e732166287320aaf93a4c18c3ca7c5352ac993a8c14f274fb4e5f0d)
(k 9 14 0x19b051862beab93c3430e6f1520a187299f861cfc4ea7caf9bc8c6298e43490b1d3e28c669472724ebb216c712a9093324d9b0f558ab0cd55c3c50c54938a338c35920a5319164fb1c93a1eab04f92949afd3a21c7b22ec91614862a8ba7d8e3248bb1c8ba4ebf2a20e6bf98a430f559c4242ab115518ab286429f62843d0ea522a90a7c4faad8e4c445d4666d04a0c55933707f23cab5d89387387aad7e23c0ce2b9cc8b87aad9295a1ab424685abd0f4d893a163cabc97498a7628af22cd35f87325c12128a750d4fb142bd2743d26bf0938789bc3ce62bc38a2e1ac95692709d62c849398a58993090c5908315269d4a64f1718a14ea4c9d62075ae875a4a9a2b4954f8b129c951d4f72764c35472f1560a99f93b0327ed36190320493aac93a0669a757e10b2eac4558bb1272707d2762f0358afc5284f8969f49d8ba0d62c7084ac4af34cba42c50d0b21563093eb244241f4fe42c55624fc9fac57642d3f14b376993534c69cdd1781b0d1e30c63a94648c3324c7589291868f31d4a5d0a50f2529529f63857e2a69cdc8a93f54c5d867d1278b93f40c584e32734cab5f90315f48e0a4d6073f45d869d518a12c48ba168f2ac51a0628d2740d3a2ed621272755afc8186328e2e8588723ca35890b45c9092145d0c2862a85ccd0322ea34f851a869f2fd56c713e5790b45450963094784254727558b150449d570942c458a949d471763b255b25)))
(br 129
(br 101
(k 7 13 0x31c08f52adda7290d3379864798f4f0ce31e0a64c5c33860a952e1164098e26cc542d82a513653ac60a42d1545d9221285ac4828a92c592c31a682adcfe12558c2d1734d1e060c16460fad319a528f30590921544c92345891a798ba0445e0ac74fcdc335054561611f4d8b84c51a52c5d8f0f)
(br 91
(k 8 14 0x7b24a8b1259fa3e4e61e9b08595b255f8bb42d430fb2582a3c4d91a45c872361e12145d0c4ca7e8ba4621d1721699a0c957e17e9921da6524a71274789b9f88b42edf2582a741474d05fa4cda41c962e20b2119282c942fe4b17458a6a731f060a95425f93982c852315a4e8ad6494d2655f2757e13b1f82c95364e468d341febf25186459270595849907172648b856a664a136419167d22a8d11622cba454da8fa6afc3469acd09d509a613b255f8d346a1c939279c8a694a6d1f49d92c1617370a330d2b1469b1630b27a2764b235083894241c245088f11ecd41a641cd1a42c859fd06d10c329d3b3906d528afa853b258290524aa524a9d698a928449ab422eb392a74b5a6e28692d2e2e8b24a13b2548e7e8fa6c93a3e9b8ad2969d928672742ea2e8ba1c2d7f29)
(k 9 15 0x48c9f14e45b2448e7e22b3f47d4247592c311a5097627d8e6485293ec710e21d26176a524e2f0f17642d3e2748f49afc63b2686ad17613ab126ca3638a314e858ce42c9b4789b51cdd8604eced0b58b1c6391ebb11f57c45cdcca4e88fa6d4626c9bc2d1ec3828bb0fe4f89d27ea113d27f0568942a547b0da60bb3d1b43f952339a67d067358d350d1685a744d90b13f4d9f4499864142ed2e169d5884e936459a73b0fa4ec2d3e8f09d4d820a719da753ea312626e8b42d3ead5f86394b1d0f2518a326d8ead64c9413d434d89b5887b539462c57e10585c94416172720b1720a8b8529b4bf34e4a20a69a4c1e50569b0e3b5347814a56a1d362fd2624256a2d3f4310b458294df2342d364992b42c9b6199c4f89b34d4a17e82a168ba7c9e93982a94da1a6a52c4fa2fd5a8f13e5298a30cfa56a8e6e1ec4d96261c3c217414fafc61892a1d2152b4c859a6a109b3783786f92a6c69a9d4a1167111653b14d314a47c2d3e26e8fa6d0b11e53b4d87054e90f41418a938b8d361d2c24b3747d869b18a4d925699432fd055881f4df1d45d921ecd31058e98426e0a69a9d3f3b22e4164e4e63e324d30db0513ebf92c2d8ec1)))
(br 133
(br 101
(k 8 12 0xe7371672f45c919928b91755c5420c738290564891b35570925a4260abb156182a524ab10933ec260ac70589dc9f57863a7c2949f2f25e6193f234b8336474f31c5884a9bc9966abd562ac8b956af64ccc5598213760cb54a2cc4e51547a94af21a9f0deab4a9098284f9325492d5292c8a852a1d053ea1a96984549414cc9957a365ed315a4692d828ad23562265552829883ba4e2e4c931379e59a2c4ab16e5593c6692d308d34cd1b2b0de2c50620a6699d2620d5e1628d15222a8d58d351f179b80df5599a86cd0ea8b91782a944ccde1dc6114d999bc7d49ac58f0f)
(br 91
(k 8 11 0x284c92c63450949c144b53966aac14346ac4cd9692d25acd5592515e434ab8f94750edf2d82aec09e8f9b9254569e26f2d4557e8290d1a32929a23cfa12b50ca51b0910e1428d94c565ed3192435255f836abd293460a324bf4142c5922760a7359847c15760df3918b4d2fc4c9a2244995db35564a4b0a529914254847cb48d4c892a653abf1294c855c954a1f480a644cc953b0569c9c50e5a989059c943133315265e50d4b25a22e9abf14396a73050bba68b39cb355633413a344e7495894d66cb440455b459b39a985fa0a8b132829050d1a9b35567321296a2e45a0c4ac8baa92d4ac22a6da6c5d1e9314d5888b5357e82b0c282ae91687978509534d5fb4e6f0f)
(k 9 14 0x25a58aec31d621267d57956c92968a89f9689393afc5589b89da5ac58e5db0c5f94f5585fa85862ad9210e82b1cc352b4c698ab13ed3618829b423ea555cb5762ec4dda65dcb423e5a3e8d34ec9d7e26691926af31487926bf24e879275facc2756649d7ed397a6427cbb1624fb1c5dc8d2e12737162bb1765993e58b1d420b343b1c599762cd8eb187821292b1d62b32128a92593a1e935f88f1170d12559b1c9991613f3324c8b47837acd8f3b21a2bd1e0a545b1d671764887a2c45aecc728264a54104911c4decd23e3344fb266647c8aa5a91afd762fd1f6389521c8aafc5fa649a83995d9291c241ce628ac5e1f431165f94f0ef1f14f49d2691afd762735952c9f166bf63c9556ad10f5997e4155e4cc998fad3267174542949f69c9c2ee0a2bd925f8ad4b61e295a75347841c3c4393f330af9988f8789f93a4c4ca2e8290f58b0c10f2d52b4e6e4b53317e1329714996ac5672720a1672d588974e5870f04c9a3274f88712792c154ad34e8bf10f43a0aa53245f93a4b87d29292ab592b310f07d5894b2da492d80882a5b170b1a6a0b270fb159b83eb244ec14bf92a4c4f8874dc4bd0e82c954ad325a4393747e0a1f48f58b0d8e2929925f2d25e27c9993a5abf34c68a5a9cc14589174a91756b261ac1)))
(k 9 14 0x1ed2b26e29d8a5fb4c3261a4364633419d9a4245f91f66a66872355863c5d23165546a699a46424a522e9305f4ca1323a1aad76ad1924e92f12ac98687f2749a8a797c36462af0d5d81bc8724e1a95021e5e8123c49c352aa70c79ca4611695a9c4ca0a48cd14cd0e9b97a95a64349188f2729d4dc4ac36573510e4ae0a06f86cae9a9b26e638a125d3b4308a90d27672a79589543576d361b040734c922cd55953868689330d2ac414cd86a9d664dc2169ab1415861ecc326cbb0995da5f0d0734c8cd689095d89919ad129e72ab9190d2ec29d0eab0a59b93a13d53c34a0d34999789d272a782cada6b708152833d3543588b12655d505099793350c56943588b154a4e2e50c235265349969cac49847a4e87175b9330a90fe39ac69b2b15224c58a3e8717618d320a930599e5273b12f53c8c62953170939785da6446a9c4154e57aae6f9185355ea98bac423448932b334e5652d3d91adc12360a9ca94a8854cd62c386837c140f2631ec6f9d860a4e0b2f11a24e871708d8b85d9531715146cec2362f4349ac58e42469a64c324669a124c986431a6434d395a46a70932cc37b4e7634ca8a5ac30d353a2e61c365622a9eb143ba56122a98ba544d842cf55245d1ab10c74aebe2a457b162ecd99d341a73b48e0a21a69ccc4b5a6990ce69a9cc34a93348d9b390da568b76684cd0b7d0776691a794262e4b47917cb745c84a5d3245c5761d0d56cb)))))
(br 100
(br 133
(br 99
(k 9 15 0x30c285564d8b14f8b35fc745592559b346989541452a2ab1618b1454499056987f21586a592a3c7d8bf99837a54f723a45d1a2561a10a6f52cfab10de1c4faaf24a2348bcb4e242afd2623c9312997a0aaf6989525a7d237171221f52a34c6f42c956625aa920a8520a4351546c4bcb5628f61c1c0cd8ba4cd3388aeacc55a0e59bdc24a6f59842acd56cd1564988559afd42126cd3dc55926619c47b8f794a8466c055240434e825091780cbc9bbdd4afd09fa183dcc51539843e62504c24f9e41ee52950611c4f6cd4d9414c4a4a821ec2ea2e760de970de8f2928b94cbc1ed1e4fbdc9492938a55a6254a5c5c4d9164a9d4949364a9ec4592f4b9255095314183ac52a6f5993111245bdc4bb34b1162951124a92f1f1a64951b50e622c62a9f22a24e9559afd56ad0ad9888aab493a56fda08ad3f66a25c588d356a3cfdb8881a6c458951f67b47845cbd3e5244a8f7479bc9792a9f52b4c4d92a0f29537acc1bc7d479fa0de8f1f4368fa9552a4e761224aacc2548f5293ec314a0e6869f5625f8a9cb50d4aa4e2e16650a731d2728381be5a9caccda95125255a64746d49836cd43692b3961a960ac1)
(br 134
(k 9 15 0xf741c2d495266931b292fd16e25d56255663355f39106478af22eb74683dd6683ca42bcfa20d9b394c8af1a646c91ccd3957cbc59bdd961964cacd2a152fd15ecb0f669ab44bd96152c3252995bc8c4a47f25cf734d524cc94bec4d9269945d5f0738d845b9962cc7bb2c2be670708b8aa0e5994bb0bf65241c979eecb1178dadc2acb36596e2dcb34ccfb0a5cb53357c5e0f6111b2de462dc4d926af8384bd5f2740d1b3dd66990b3978b37b9072cd7efda4859ca49516655bdc5bb34839562656622c599f56f059ca44568ab27c2b69315292b38d8af1494a93e57c54b36593307f2bc972e84f9cc5a9fc4d926af25ce256d260eb10f7478d30b547bdd96254b116a4c9fc4c8c32665a9719661966f7037a569ed383865c9c2d676d31a66189959bde5e0b339a643f85a9c53e13c7f4c9345596622e6f2d53e54d1627c4593eab2cd32791164dccb3987f619a68f8dcc414fa5acc2cd231716e4bd6699a48f79c93113e34d1e8b8f74cd2413445a3e0b395a8a49e469a3c49c5d5a0f224c5ab4d1f3b24f171165a9f624eb34c9278bcc49d8b382ce52ac1)
(br 129
(k 7 12 0x32cb717e5b91d3f53ec10a1a7d5a2944fab58226d555b882a6c87a5c56932829fc9f658bf7ecdc2cdfa454b35b8b365856a6c56acc2c4cd59ade3e334ad116204a992adc59bf57f2911f5b80cd92a2c95a79bc5095a7e9fd660cd4cc7d361224aacc48e6e9b22e9ba9e8b5f8cb2cc919a67e99a99246555178aa0433532829cd3f1b)
(br 139
(k 8 11 0x8acbc524a4a6f418abf4c11265988a8fb60a7c47b2c4be52b32ace727054b2cab399153f482b2c5b9967eaad0649c58c543e95a730cd40a2440a7d260ada5ca566af1263f56609547b0c5295a60915305021cccb54a4c9791e5f96e23c5a582a561a2e6e414cd32c3991545ab46694312b418a89932c6759865a554b2511e2cd7e0e6b366bf5570f0734793e17ea9454cd0ce334a517f154594c255125a5598a9cd5612a9f22a39a3c4f92a7f1052fcca8a8790fe954148aafeb68b61929495354c42c69256549a5c5455855a554b3994b2fdfa0cf5166a45671b)
(k 9 16 0x276272f74cc7493a4afd25a9d8b8cb4fd17e7bc753209940a153916248cb60b1b04bb2cb72ea4a0f72ba832d4c91b3dc4ac9c4a927979ee25d627356892a9f4b24e34e967bd05fb291a61631d4b45290a588b156d3e3613f1b3f5ee2b4589ee9f2fe4e32c58a5b1b14a2649126c9469a8246d62ad17e7bbf61eab19623e1e4bc2651ecb7b8c38d869ab430d2a09e9930deecb186fd4b8fd23699236162af94b2c3f6524c5328f1967baad4a32c65936992522fd2f4cb0c6587bc752d236cd4caae4625a7ba4e7ea6419a99919828124e415a64c4c17ba3c2fcb13350529a4633505399966990561c6c3699a34d5a1ee69ab49695e69b2d1b268f746d1e7eaad3e474cd19afd1434955a34c4a94b0f3dd9624ecd3ddfaab15749ca7bdd5a286f7335fb2918225532156851ee998e9251564c92b09568bf186f77e8954959b1b59cd47e90f3dcd39d87ebdc5bb35321830f19b398287bbed0f12a12d4fb060ad34785699b3915ecb24e6995e0deb32961f2516666bf55634c1cd2e3de4660a64399ee1ce4f0508f928cd7e8d365aac32cfd7b8992dd9a22a52b2d2558aa456957608f734e5e1bc7f22a4b98273658ab18669a949cc54499861d49969b051e959b8cd2cc4b95f3323a4bd5a7eb4c6689334cab23a7eb2d5253d2f59bde532b)))))
(br 139
(br 129
(k 8 13 0xb71253f5167db04276a3359f707060a8c8b4fb2c518a33594328c4967eb71155b9154d48151bf5161cd051fa6199c7e889306a23062aa37d8398c345c3c60a7d97372860b148acd6e17c929ad4614b2f8fea3296b716ebf458fd30c49916bf1fa1fd4a0ff434fe0ea37d8b365ca4a195a24e0e05f7e9e546127431faa1a6aa36085897f0717e4fb045698229f417eacc1ad3e3057ea39d8c130c24a94c1ea260a8df6c70b72a42da34fd2cc2f84397d4e11a8e97cd6a30875398629d6e47415d468d30cbe8b9f8a7378b70b72b56282acc8e91a2b4955291d44966a304aa14fd598a514f4d14efd7db0cfe0ad459466b16e5184aac56612ab3619fd7e5247dd444c5f60fb4dea2a335898dbd964f131668cd82a449b9357d96266866cd460d460aa7137a6923acc553f1b)
(br 125
(k 9 13 0x50c5050d20f299fa8c928c5a088d152b194abc519864a531495521873fa1b1c11ebf3186721b2f49845a4cc33049a94127e6e186a994a1b3f518cd252a0c54282cd49cfd5e17e6698c5093e539ccab20ca5b0ca88a52268214b294d4ae2354ea363bf429caf16282a7d0613e732bd563043c90d609cc4c9fa609524fabd262c4ab22ac1a7c9f95e9304fcbd31868fd63a242c6525598ea515a2924569a9ea7e1a63b05472715650cab32cc63f45729ccb1967eaace60a9578e622b4345cdc7e98292d4c245fa6594d60c352611f250ce3cb2c52bf47e926254fec161c3c29c9f398306a6a722a9ea0a9f318531534793150d3e63054a3cafa99cd9613e4c6a66348c549fa26aa8ab4fd4f8ad589cd56204a9162ab1499ba86152b13f8a71225662a2a48953a343f8a93054eb19f98c17c893049e5bc7e9ad224f491988c10ad234fdc193c7e91a91a888b494b8943accc62a9f518455528726a8aa7c4f91e2fc8f27ce74726a628a528dfa570c5518e628cfd54a9c2c62a628a59a8c17e8812c65229c8927ac1a891512a8513d42932a9989fd871b)
(k 9 15 0x4fc8cbf17e4a8ec23a85234815b9232fd3e6b15a29d6e26ea18b195ccc968899e8952629134a3a58d6c3999aa78daac8795652c37b1c638a721a9397853c356f0f9586f146b73f42de2a2144f96e7d488a5d4454e96fd92a024553d20b514a9fc1633d474ad2642450e39916b725e8ebf6b6494a99632b031cf4fd428b15ba44fe2a25899ab723afd53c3e36b32661532b6388b2ac9788b5b8854c445a949e9fa8690ac14551f2b878214a939afc294a945838a924aa1443aa66610a952a28090aa526212a85a8a02a93f84f194b3b7825481a59fc731faa953c3e36c3086a369f51820d6f4b1524fccd5e23c5395e732b6998a9295868b12a14ab1548b1162a93983154e7945a4c40a0a5889da46a198c619c45898696aa52aab13b989827e897a442ccf245cc43c95eb12663b91e49916c1a6c34152a75986330d1e2cc631694c96f52952c34588f12aa71864092a890b1ad8b73f54eb339c6e1ecb)))
(br 145
(k 9 15 0x21ec321eab0f77d8d324e32ca31ce128abee6e2bcf7558c30da9e8a156bee369f0ab02ba65562958623a9eb0e7f1b87a0e3dd074542ad9b1b7daa40cf1f29c2549b608669ed6e7f87851a0e6b0d34c8d31fe0a43d0721f393199a7b7b91f29cf75587b8cb93c1e5209f3995f470a9929fc698b530cfe16266add4f0f10f3356a10aa961bdc809252d4c39e866add4f3f2126194e09a8521e66a9def358dacc305463d860a8c43d4e8fadc8499a8ec1d361ed077d84f29a8e9fd960cec33344dab44db044d89f7da8c3044699a814dadc409254fb2e6e30cbf34c4d97f072964fcbf7da8c5a98658b2c6594b518959967f5897eb71625fab43da0e1ed0751853acc9b5bb365221cc316e598b2ac3253ecc34d82f9ad4626cc30da5699a871463d9865f538a311d2b4f6b32dcc33fcfc519364387f61afca3a9e51cb9cfc50d3e9a28d9a2ab714d4aba8ea7c745ce6ea7d343de629ab34e629f551e453cfbb8aeab9cfc80c7492b35029f8dc0c4c636524ab07f599a7315684cd6c4c96a30cff490d3136912c6921a6a998a9d6e16b492543ea9c5392e4ab0cd36084acc44c47f5a83eabab14c54e8498c588d33d9e5962d458b0cd30bf4dc24ab90f09729cf757162b73e8a32dc9b5fb04a397e584c3173a6c267e0b1a4a627f07b9d99aa7a7c6c8493e87b2e0624e7b28c13f273f92757b2c9987b0f6a393cbc1524f978a35f8bf3f87b2a55e1829b28e7e147274fd3f1b7d8438cb26d6e2c4f621da6b50af0fe9f93bec8da1e69b0c21e8769ccc0b321c9fa69e56a7d9862fc9f99cc469a061ec57bee4e99ca4566961066592a5fd946592a5fd366249cd394c260f0d)
(br 130
(k 9 17 0x8698f5310d6096e214214fe53ced2f09cceccd53ade36b31662c4c186b2c272a9aac978103494050a8704d2450142aaea71b5982ad0b1b3058e32c48adc2556ac186b4c58869cf539608cb042d467ea48c12166a085609fea71b598c18691b0952153669b058ec30a731d0d6098616a265672f25647c4253f2b4758e86b05a6129979292ae56b3097ad502589830d658264b553cb8aa280a24a5a9aac224c186a8c464f64f8b524e9955acc4658e14227d826d9a8b13061ac38dbdc3056a31e4a16b0d07f202b54953e26501293255bace362532b0b75ac35960b5869664958f2f0b586adda618f2b139868d363c6d870724e30e3646527272314d39e8a8a144292717e85a69b66b1b4f89394b25232c141c216a65583f9ee856199b1b63883ca43065f191024bd2260ce4058cfcf6a39799615e58a4c9f8393960c9c4d539a98bf558a3182d3978b1305871b86bec3d9194358221aa33056223231e3a86b05261671b11d8d85392b1ba9b044ed461eca310a3d9473f276b38d8b12cd961347125469a32b560a04519394dc8d9f74724b3b60b1d3e147251628e844a8cb123ea1a6c6c958b12966ecb2322373536a3a86b05864fcc124aa487b28d0227cc3368b14959a495498ec6c334b54091d30cda12558b35672909fad5022569da7d221865acfd6260c356f03)
(k 9 17 0x8599b1c494a75b95b29d56b3166266b186b2c558ad94eb30f624ca79db1e5ed32a64c53f8d829ea71b5993346cc12c61a46cab14e559e4b163b0c94a1a6392931e4a27c2643e90b255bace3646c94a372b0b75ac359618e86a572f0a34c93f54ca354a1ab76984fc54ac58e69cac43d6251839aa57f1b61c1c4dd3e304fd41c7e93f1b59841e564a5663061a93658b331c4350754829d4ac163a4c8093b3061a9f6990d18e59a56fd132959664ec9dc3e1acb21a518adc3d01a990f59c6d564bc548c16383eb0460b2e1b331fa29c7eace923f66a3161b1b61bdc305077b907588b13dc60a0e7bafc4956241d7e41def290b128cad60c345897e7e94629cbf0a12c4fa529bd82c79d8459974d17e65a643057e7bcec4ecbfaac6c45932af8c19dc342fcb13e94eaf83eac43eafca0bde76c74f89f57c458854c9291ed1b4ec9b52d6a52cfe315263154f3f05aca6971f2364351b3191b1825ac36760fe7d2d652b109b3e860a6d1b4c8994a43690d49ced16bf5b9332971b0fa468db0d0c17b88558946c7196868a8cacfd14a25d62c128d8f5f18283a7e3dcc18682f8ff4b2fe369901fd632baf8b53dc4d87162a8c5bac67e3dca5a8e3e52d1b5fca58703)))))
(br 97
(br 130
(br 129
(k 9 14 0x2322863b3f13a50c8c3686714a8b9b9232cce6294b34e84e942589a3231a2a5518698d1284db3f0b5588368bad368942a547c944961e4f63e13b254e6469586d06d5aa732909f2cc50964509b64a9d12b9c9a258c367e0a1929b48589e9b49d92a9485c8c1fca8a12856892b368a545d366eb7036a9d424dda22734f3d91727b1f0a19cd3cacaa223cb13469b375294b2174f599574dd4f918538a711ab74e86d1ed6a71042a96a262a321744793e6d0ba9d9a84e964b69b56ea10f65285ba145b9fd66b10a5a88a70fea5628a56989ea536d34c44d456ed19fc6c5b92127ab34e92324721167415a84ea525366f414854a48c2154d47a94b358b2c4a84ccd5398d850a14956386522e8f1a64cc6e7a272c708f47d368596f3711e9b8546a6a712a529bc8d98e47a866a26ea7c6e734d136264655b82de6f2545d1e26c91a2eb734e373d3693f4e49ca7f1b05942a72c78e8892a22dd3f16f3714f35b788ecfd2b4dd268512695868bf90f1371fa99473529e54e1f3909b8fa473d0b7aa94a26cb74650b47cdc24d3557d365456e434f747e321372529c9569cfd3ac1)
(br 141
(k 9 17 0x6296a4fd424ca2451917071219fa922548b25a9ea2e9aa3ec21fc8b4ca9496a6ac111f55d179e83063f53183579a84f92b230994eaccc1978c19b8712dc995345bb443796f0710b3796e9ab041be16304999a89d5bacede7309b28c8f2656a589822253f304545013f84f85a42a54584fc9fc8d6a5894b4914a295966d1122d67e45d3f919014854a991a629c7513669a94da0ca9b22f0b34d32c14a83f91629ce69928cb716e53d1e08fa4c2cf745946a51320ca194da7f22c8ea3d4ac1688589eca50da5646f0db354e8699371d1366d52b058e13a7f1424eadc4f53a1b52ac111639a65674b0ab45880a353e48c91a7e4f98ea713eb71965b932b34e843ca8cfc6f216b738c346989fade1b215a883a549f13ab320ec75090d286859a64d45d43532950f6438c73790d4d45b9b6aa4d45b8df0d31d1e4d4d329c7d9fe7e9d6091d0fe950894ea7c1ed3a3facc30942274859b4369fd82c752ce448d0722e4fd5186ad4e20c79cc749cc1c14f39959396390b2de2e6d254235324f42361631c7153d34db355089fd255126ac7119868b72946fa483d8de3fa766ab301ed7f499aa556222f1d1399598e4f62e6d2b2a1a2e951322653a26c6f34cdb350d314eb71394fd375b8589be6b51b7a2f0d608918a12acbf26a6fa9946135388fe9f7da74aca465bc342953656d6f1d9088d246698de2dd7e2e88d9ad3437a6b0d1a629c5094eb7294da4c8992c452a3e933d68a14295f61f6c147a0e4d5078f8c1294a113260b4452b1cab860a6ea614ad34d6561fc8f21c5298317a1a561e14a508a1638a129da21fc9b34c8d11a699752b0f0a16388f1fc5f68842932609fc304fe5d10a34d82774abee7ebb)
(k 9 14 0x21ac1086adcc18faec608d197b4c9b8b12964ba72a560b1c5d8d16998f0910d21ad19788c8fec18b83061a435a32f4b976242295a2484d1435832f6990d34d2509c97e424f9a24a5212433986a8c45d1e1fcd31a69f4e869a4d2386b067e14b2524245d0b96a72c163bec4e8399234b9235db46520b7a7eb5389a260b4c9faee1a27e8b976fb09797c2d8e2ecd3062a5cfb9f8b5255a70d1f63ed4669a745089ca5d4a7d9a6c790c1c60824ca563b065e2ce8614360c841cd3e63c944e84e98f2118f259fc1c5898213d3a0c1296429d4f9a227e838774bac48cb061b2f7d868ca427d8337129599a226ac1638b13061b2f8586998251a74ab029df7212429fb053a55a7c4be1642e0e4fd82b324a948e6d191bdc5b9962168f2dccb5286590a9d608ab54e4242cc132c42c8392d60d4e568f095b4c7509e4292eb16092b83a7442cd352a4645d2165aad2a292a5a72a1a5f0b1375321642d96ab598b73044de5685a3c3694aab6885660e9ccac4be43238689d284b113985a94284a54d9a707052a6cd39588ed2c4a94b4d85b058f0f)))
(br 133
(br 88
(k 8 15 0x1fd1ea5c6c52c3c8d9ee04c8e3074bcb4559763fc6c83bdcef0d26625b075d9ee1de360e70f2ee56156478ff1b22a6094b0f14a838fb60aee2e9508d25d322959609783997331964b60ef7097a9f2341cef1b8691b41c8d84ea0e1ea514a5dc562e0e70f95aa44b576454a58790f3dd2f25f234c83f87791a6412d50957178a94a8f8d85fc6c52c3d6e1f6bb2467d97ef783b446084bcbc9493a83afdee1328bc9439cbc27596ab87842a1c770ab4299c559cc2557e7f8dacc598951f4a547887d2446cdc94a6e2cd3b255b853cde5f91f1948c4d8952951e4ccde362cc950b54aa3d8211eb511f0f65c0c8795605d50cdd0f0739b8a587915295f725478973ee0e29afb14d4783a90f2d4aa5d82c7)
(br 82
(k 8 15 0xc722e45e931b2060ff1b8ba641027f8b91763b0434da243d1b3f66a1a668a3c3450a5489e69a6b1ba68599169bc3c22c8f68b4c2866b1b4c8d111f2b9489bc6c4e91b4588b47c3e2e21e8a9fb411421761e525a64ac879a74928d35291164f835a351f1763cbc46c4ba1e22a96d6541699f6c718e22c7f20e1e7dc5d8231c509568b25655a52970c17d9fca09561fb4f4be52d34789b95611f6f46e1e8b236bb34c3c9a67f4ca546088dd349287f96a65296888dbf463b04cb4a47e88165aac2630f328d19692f50a666a2322666f1b32e06f7)
(br 76
(k 9 15 0x86aed0325ca111b8b846cde0640d1b86ad4fb1254a5a281b4c22d03183179b8b38dc3c5a8b5479253f51ba79171255ac0e3e46e1e0da8d88f60c0c40e3e46e1eb32365590f59b44f34b182a088f459a640c7717c69a7c8fab82fa464b60e60aed0315691c6c345358da0e60b4c9e2a494a1a48e3660ad4fe26a5f0a9a698337098a366b1b87a542d53721a2866b238d88b34498aa43ca36b38789aa52b312d3049e99c352e1164288727d52d169cbc5852e2368d988fb2acb5868d3235a28184356a91cbc4d65e4d6370f5992d2372313792a3703344469423f51b55cd50d4fbdc1a29d4de1e28e9aaa49f7b8a91524ecd4858d87f22c459948790d7b8a5cd48ba9eb78d93c2dda2d3368698654b636a943427dee69b46462a445b4c8b88b86ccc8b92d45c6e0e25e9d10a9a886a6b554b427d2d171b21e50e5a4a413da24d56794c96960d196d2442917358dbdd6648d2f4b52913a4a5fb351fb0d4b81b5a73714b5053a16e8fd2e529bc9486a52fd29e9bc6e06bf)
(k 8 15 0x11e60859a74838c77ea848390f65831e1f317eaa46393ac17b84f9c481b4411f034e8b345d034292ea11428394b4cd032ac4590b1b7e89d22d6ea95f84b99632d66206bf5ba7425c24da67da465fc1ce225c4bcbc5992ef765869a0641d16bf5baa41ee930975fcd5fa22a368bb8392e954796ea1949d42fccb3f552194a11424abf4cb3056623c7bb2cfd5585496a284659faa93a8fd32d56f70858d887a37175ba0ebf8e87daa45f9ee4bad42a5f6fd1522747b90d97a5d6acb0975aa3c5a9a640d7eb794a045096a1bc5596b590da4ecd6622d4a18a9173dc45e62bf10e2857e17ea136cd50a11e954bcf721abf8389a9a24ba74478f75591740d7ea117e0d1a4bdc9aafccea97e8953dc86a2e25e06b51037baa59613b1734529044a74a1818a168881a84d154a1c3f92945a1e435a629b3781afd6e8d))))
(br 139
(br 125
(k 8 15 0xcb2065dc1cfd10a07f42c6e6227a4ea5ac5182fda0a641c49954956478a95385a92354a64fe1fa9932c5aa3e063f44aa3c8389336a657627e8115f3fa7e52c549d4549a28d4997d46284a911e41cfdaca348388d2849d255fa8163ca41a2a34c829e368513246a8d4240c4ccc53a10a8d13a9923723548810ca990a97e9518da3447a5e7e8a710a9f23e36a13692f0ca1948d2854f1b44cd4479960ff1b9183fa3ccb28cc714729d1a9a89921ca329d521748148c46cd4ff1b2f90308d478bea306892a8d47aec47b1e0e29a1f49da19fc49c6582b1090c6d3e29e1e11f033391b23611a939f97c4ea369f16a328ab7e86746a3d465d8a308d51a7c7e86b46a3d8e48463c544e982478b519547250b12167a2a65ab69155b531a6895264a3948b11966b1b18231c8118e95a0bf4fea5)
(k 9 14 0x47aed2b46c99a362ee82b514145858d1e36bf1962fe365dc8c52dfa2c54b6589ac6ccb918b711e8b24647aec9f93e27a146c52369a14e3b9aa3e6f1b5082dc8f92d2c5b91ebb07f9196d5366f1b11ecb5a85184953ab35bd2c12ab33fc6d7f031264588b2ecab0da8a88b2ad4a8f9288b1632b2ed6e2dc81a2c5a863d34f32b16286aed82177414d48a9821565d52ccc12ac1a08c19a8792554b2b7e85a9572113222d4a7914a2354e9513341879498c10e646a551eb165969047a94a7a4d4c2a5021e4b152d444054a2949e1762633d3fa9656102529e44094aa117642952295628d53d34162851436fa58a1236c6294b10589026542afc92a6e958819ea846590a8da8cd4428a90f29d2845494e448a759982818e8b52aca91527f12abb18e4e9765488742a9d1a0b37e90d090cb4590e538b53fa144a97e1b443a15420fed146cd5325bca914f2330416e3fa154eb3588a94cd6f2ec22ede2848d42a3c18d625a8993f4f27f52d66370f))
(k 9 18 0x1a23453211555b45fa0f258b1d8243597331365d9961fc9b59899688b3aa6d12cccb5583049953cbe1b2316663846a64ab6884cd24a5976c71234c532d13c88b3443fa461fc8b98aa4b35f860d444d8be52aa424b3147826d1b314cb442351ec7054a6a9953acd622ac9f8a7d9646a9a66431b008f46ac6bf2d25e0c7206bec11c497a6642d3958d343c87c36460a34fc8c9089b136bb58c3c26e424fc8f51b4c4e94258a2a2630d15b4cc850a26c4a52da3a2d52bf8dc1c294c163a1a404ab0fd55a7ea948455887a6d82c70d34bd46464d32d5821170f65c36663050713f370548a952cd64aab9184054255cb486cdc4d53f2313e3f5528688526a9926afd59afc5393629cc626d52196a9458a726d8e4bc4c94f5359c3e36f70bf48e36344c18698e08d919a71b1a6c7528bf21a54ad48698e8da356232ca51a254ac416ad3609fa3dcbf838f765a04878f769b1c549622d58243d970d1315f9a691c6c34d4a1268faf64e6469b2ed2b839fa25cd32d41ac8f698793dd36a5136b16087b9630d65d7ca24fc34cbf9fd4c464b513e8f8de8d2c61a63a8e1bd0f34c4dafea74d1021a70716ac132e1a4cd8f5f31892ac4f7434929968688d8dc8c7e98290838c1cc111e4dc94cb58c3c41e427bb4c4ea663f5361314ebf428d3b25a59352473f8dafcea43cd31fa1ae4b4b0cb196b52864641cb11fa798784d96e7e9b5075f8bb098c967e8f9ac2fd1e9b69d4c2c48d87891d24afa1ecb5a97f0d0fe55d3f53e4652d235f83f94f4b29f2107f4dafda71b4c87bd7d1f4fc5b8b7a5a320bf0732c2a5620a347cfd0325afad4479254c8a520e92ad4f2909077bb4c3f4b79fa66b582dcda23eb759c969616f3f8dafe5303))))
(br 130
(br 91
(br 129
(k 9 14 0x5d87d2d4a73dcfc85b046089f1ecb19fc9424349a199614649916c1296a1a76b313b2d82cd05173f9292724b1f14e92b0465c8c3d9494f4a7918a78f89f166b11a67b92cfec29d10222d1e42da222c45d1a6d9f8276ba8486d9292568a6c2753ecb91868a8c4f91a236168b0ce4e916cb5285b28c4e93d36a6c28d3d4fa2c1275d3693b0b60cdc3f91e4963e1fc65c9c92c7d66496461776b2d6b523b3919a16acd274f6204a13463a13b4920466b4563259fca469a8e30492a966e4ec59cf4a3d0c1624fb2ca35298337b79274dd7e4dc9eacc9eb049b88153a7a0f66d92d363e47417d6a9b91d2764a5905f5aa6e2ec9d928a134c69a354e6d0a317d6a9b87f928b5234d353a0469840ad4d34f8b58e8539c4910d353a051a48cb52fd634924a14653cf51a5247b48d6252444d463ad19fc6c4e98227f232ccb14849cb053224481264c12c434cc54093212ba3a769f6087d195637908d9f8b35882c67f194e5836b53891a7e7119622cd3a689f1ee7e8113f3dac490a72c15a92113790c6c8e91a58d35a30d)
(k 9 14 0x11b34c9188e91b435d846d325593b5b2952365c5c32c5aaee462b67b22c9f916a70e227e9d25ea740ad453b05a70d0adc6c4896a66c96462771b0accf55b8dc8d7625f0d23a10aa7978a52651b1b69b440f634cd18ecec489254ec8d562c49d8c18ece434d4e68cbe1a2c49c8b1424fe2c62e29268d6e5e770daa48a5304a13463a1a35b2deada9e5e24a6594f5113a42d25633d8dacc3464e95825b2394b44346470d5d9212744c85dc8d6b0d658242a4d2d2b4eacc96a52d10f645982234b592351a056a52da30d69846a2c202734c92550b4427e46cb091ad61a27e5fceda20d196a468d1a23367ebf8ba8c47c8b14a4e9fcde2449934468c04a4a7f255faccad96a0de494f69d24aa5265660379f5331d2924c9468d68b4e370705f82157e9d8791b1322665a1cc771be1e9d69d25662ec5d9cc9694311737878ab93a0c879769309d39852aae1e1224d29636b38b9232ec3056ad30bb5a9662724fad5a71b22e5a8b39489309f5ab4c4cace7327868609cd2324c4c94aab08fdbd5660a4623e0ebb11a4a5322ad4ad312d60866aae46495295d9a7091065590721ac1498a6c344c942559cd6629492aad29435a72723a96827a4ea5928c19bc3c5d9171324dd0f4d88d55d24e6294991dc21473a4a7da625a7f1cd0d10b4959c6da30b))
(br 85
(k 9 13 0x9f91bec6898e84a4e49df64acc77ba1e1a6d1095858d387aecc752868c2cd359868c2c68aec50e2e598bb335a30f10a66bdc43da2d328e472518a29d9a958bf868b16391f53da243423e9ad120243d4211a9968aec9aa2e45d42408999094d68b151209928e2ec511d9089928e2ebb14649d6ad11a651b1d4a34c57a1e28efb5fc343496215ebb2fd1a28d8b1707ba157e6290d3dd9a9f13e5788d628a331418b5b87aec90a52cd4cb464643d010a78f8526172529d1787b1c868a114e9136826e1f5327cb1a4b344886d1ec9f42d1d5091d06b22ea79be174958afc42c9b429a220268c3da69959c6c53d4714b178d90d15f1714691a7e4e2958e2ded321a63a6e8babc6998f0921a63858d3d662ce2f1b069ad51e0b569d34a548d5e4d4b134cb321280c8d3f27858d331c86a3c868a563abdee1629502154ad337b1c318429bda6b304bc246f0dea5638a1a567749d010cd37ac5670b10b202d3598b52b2a786c8c2d54a2c4a7918b1286630de33452a14ce50ce70b59c5e1ecb)
(br 101
(k 9 14 0x49e167bd4c49ea7030937ba1e81c3485a1e28e9f8189da5ef706f9d8a49be170f49b1c8795e5192a0af7dc9d1b4f887a367d98c37c2c7d94629af743d268d63846d1e630b54781669a8d37c2c9f81a948da424f84f903271270f13e18d2b1b1269d8b90b2d4fb23624e4f17126879f7210a340893428fb4ec661a24d0f25a93831c9e2efb1270b6384798c6f0de1bd1f0b0c74294a4ea7e06c10af3789d4989345d022168b8de7322e830fe1fc6f7b97687a4d2a1032746d3e20ca31069f13e42c2ecfb3b3fa1e42c8d37a4d8f070a5439034f8c749cf718e86c3d2624f0743c31c5c3fa1f0b4184351b9ac3d03206264958d91b87c2cdeb310b1f5175794987893abd0f15f174087f14f0f21631abc5790d87aed2a10e37c6c1fe1a4ec3d661294349d3d9fc1fd664654e1fd0f4d9be0619aaf1173c8859c47f132794ec9c6690d484f31b0a4a7a794ec0d3f23)
(k 9 13 0x48c4a9a29315e4b8e6fb13a7b89d85acc13f40c349f0f652a46d17da8c34449b1e1631df619a8f0fac713f3f8183ed46c72ed4a19a9b2ec3360668a8e460f785a742532327e06a359c94819035f9034fc13e7368c8d9a2064ac2ca512a13f3da5533235d9350cd40bec27d9a27e57a5e7b27da32308d6383f936b52928d68a954616d23068a7cb642e1e292cd3464612a7b27d7e19b35464436a31d0c64d4fe2749585d24de850de1bd0a48c8690b3e9bd762ec52616852757e9959c6c91925344c721e7ba4f2319a6887b26d275f88519a9b49cdf1b5982161a8b9cc93a4c3dd261ee872467b51b4440846e46a368b3428e2ec77d83dd270d1eeb310d4d966cd0af10af74984cc6c5250af759b44254de07d2764b27125939251a271a5cb526c7859210fba19671b23663a9493a4249da2345178d8a4c2e1b2322e48446b46526391742e1a935dc1c27e0618e2e46c8da47034d8b31f622efb2ed1e484b317ebb8da542ce167db1e5a2cc2c89b40c0c40a431b20685b1e3a1474d6a29f2ec53acc7d8fb38a4c49d1b8b81ccde49cb51b7d8a71238389397bee429508148d3e48d032a2954d92f07dd44e33b45d2351ad61a1272470f1371b37acc254de519268c893388919266f4dc0c23d8e5052a256950df034d824b515049a6f59c2c4be1a4092a63881a6cde0fe38a0d3e204485ee93a7c27e4b032069549bed3ac1))))
(br 88
(br 89
(k 8 14 0xcb304bb3dc8390324af72471b688ad096a64df1b5d8ad63a8418f09569096090d4ca5c3dc96b1e4a31cd18d996ab21206196c3576304495171bd5a60cb456c258e31cb71325258f2f09da493220da30717641c4a9ed8f2593863a86ad0c7a58cea1b0424f254eade0624693b044a6824a52d68c1c4c98e1ec675594b94c95ee4d4689325f09986a3a6891d268fa05f19d56912655a1fc77132914ed241327d275526891d2744e9f4ada488cab44ca766b250f61fcde2ed29919171769996a5636bf24a608cb305251bcd116ea987b4bda2994e819ccd92ab43b93237b2d5645d2f0f7251bc3cb0437b2d8e49492a631716e3d8f2264d1559252634d14f9dc743daaf2d37d24156ad336126894932cde28439aac6f4ccd6370f)
(br 101
(k 8 13 0x1074647ba4e99bec49d5f230af3ddf6252a6956af9982ae66af08352c3e2e811374a56a5581be5a91ad4fb8691b2ecaf18252c3e2e951060fe47c9d1b5a8838792b54c7ba1e831362951e2955f3321e5d94d264a790d336672957c8cde3dc3f9760ff07295eefb14a4ec3d26106498df0f15f2321e57c5556a905366693a2e45d3a830958a89533646ab57a7c0a914a8d37a3c6693a9f8c8306de8c8c12966e8f5a8106a55bcde1f03093378a687d0cf174688ea674d37a4e1e27c2555e2666f479cdf61bc879ec49c5556c7)
(k 9 15 0x1a30722e2747bc353ec10cd4f89ba7c5a92ac195860abc3ed5f15182f709948d6b1b0995f87d2545aa7d833386899132bf13a5aadc3e8a54a886ad53ec18190f207371c44ec9443d9a08d8db3646990a49cd0f0b639c0d6a1071516b2357adda29b04fab457a1eb7668689fc68bdc869ec2dcad81868c5c5bc0cfe57c5497081578a9abcf76888babcf786c1d7e1f440d7e4b9f623ca510d7dab69a2fe2e9f15343457c5df60c28f5fa558207d8aafc4b8951154369a94ccc93a5a8ab44a48a6c9ea72521a96a2b175fc1c2744b541378c295095a09f57ec163a4c4b89396a87c0c838fb60c5d2a41d524541ed152ec94928fb8a85d45e5b076882fd5a83a548388d22a96ad56ea916a66846c8d6e3ed274cc8b8bfb3cb60ed19485f92b170f61bc37ad50f3989b91b44a797e10f4f91c0e36232af30422a6f5a97e2fd4f91c6c4cd7e4cd599693324df612a3bd2647078683ec547b0bf43d1f1b21e5f90d1cd0e434454e72537ab412d2ea1abf49c1d8ebb1175d93e2133501c47787c252e8a9758e1a30f08f68aecc71356390f689ec688c756c544f8cd2ed5243da323929331a27318e689ec68933638ad23c46d662f1524a33532132cd4f866a64b58689f68c8e36ab)))
(k 9 14 0x2652913294996b50af22e736588babd0f49a344ac23e7646e9ad15292b25a9ba36d14c92b4344ac8b5a91ad194b4c598a19074b16a48d330d16a23e8d55b45760b34c8b352c5c92a5a14b532ac4e4fd55a3682d187854d294090f55a942056b0d12d4c915153479572d5293753c96a928691b2f94b45a6494a5ca4699322d4d39486986d3056a9910669a96b2344346635946cdc424a1176b5acc7ca092526292a74106a592cdeb30f81a1c8188ac0d0221eab6893145c2d6630323655b448b89d2060612d91aada3414c847e0668a344d854cc532b50d18da4e344b38f88ba044cb455eab94b3443450582d1498a0a74489424eca499598d10a79fe2e12240a76924951734454a2e3a4b4aaa5b490ca52501aaa5a8b4cace361828322a40a4c4e902504569414b49a4b44ed04cf494cacc11a8b55845516ab2ce3ad18789d2044b5274e92d8d92794a645492260915458c12056b0d0b50eaa111a3aaa63a2a6522361f65aa915236c9c8da82854cb45a608b9bc542048f928d143426cda8f989371165991e22e6f3110325a0a642644d91753a08d150450532c113246e2f31a18989b426c8b6888b47b0468ace771d10622c8326cd33689b91846b4c5495a4091a8b45e2a1fca1c7d2759ca606bf))))))
(br 123
(br 97
(br 142
(br 89
(k 9 15 0xce9aafc52d7ea94bc8f92f4db045c8978f826c7b50cfd2f8284c90b29648194812864b4b5fadd071314142153194b265ecb02fea69d21e43ccec727245e5ab97ea0e4642c536972963d94b25d0f4da848698e94b242051686a52bf5b8750b7a58b5326be6b132868a12d53a7b097409329b60886a52c92964a69e9765826e8250afc19e324d93955cfec1092d7c4ed1cfecb040d265a54e722beb7d2d539abf557130a15b9827e8c5116b73f53216f4b1325ba2c24a80adcea9b0b7608b74c85fa65fb534e8c13f4136a13aa0ab75c8a90f68c9139ab04abbf557232822fe625049f55a524fd4b2af0f48c25ca69495755a64ab92931e7ea799dfa48d0d0534b97f3f8395b2929289998afc4fcbea12329cc34c709712e3fd2e9e292970fe839f8368a13a90232d2d7f290a5a590a58845e82814b820e7e8550ae56e20e17d139ca5c4f8feab041cfd139cc3464a1e55b1c40a469f8759cae5821395c93994d3d970b2725a9494e60a29e9326a992240be9327e9298a159253c9785ba869f0515eb50af1fc1fe2ea7ad89cb0551132afcc69ec9a58ada272d3244e98242d3c42a7d564142a4f7013f426d3f0791898d5cafa8e2a539a9c1c9a935a39354e6a7130a996890a967218a54a9c7f14e3fc5cb798d3e1e1ec5492d4c53d4eadc1dc32a2c4d9629a9ed522634f1175781a64142264a158d6e6a24681226a19e87ed6d2598a157f1b)
(br 101
(k 8 12 0x12f20eb520ebf43c8da5e83c14809013598a46e6214a1bca599c153116a8797e11b0f4b6270790aa4296a55797e44d2e29cadabc52c55d6d5ea530452cfa5352f62a5d0243caf10629eada0cab57a9499a26316969717e3553346e1f3154c5ca8856d035142d134b8b12a4c94a4639889882a6be6f43cc931c6e0e2147d16a64a328160c343551341d2e3f8ab3247f0c55c864b15aa97a790509783a62c997853e674d41c94cc57f03)
(br 77
(k 9 14 0x2fe26d52470717f1b24683cbc5b842cdd8248daa3560e21482d6c988a19ba73078d8c117f1b182ab3566a9f0999b88f942fd558bf0eaa18d8ab285aa4bcd5052c16b71b0999180e5429f2fe3707908fd050c2d2551a0f372663f50785ca450871859fa29546b91a64860a1d491a7d42d59faa49783bc7c8f97ed50d5378d53063e5fa8c466b72f9984e66ea32dc4e66f078595f41c3b88291a853053e27cc7378d8b746cd50b53bb06270d16e4fd07408559a67520e4294681156205a6d554889069a050b075c8b716f312265185f6a96f3f085409415bc1d421ab3326f1b1aa83c2c87842a84ea949571352829aa53cc3c1134298d4aa110252b4c4490a47d0247d4aab14a1273747d0b0560b1c4fc2dd7255c8e4a17250cfc274b92864b236aa361ab5f3045bcfe26354609236a9ec91a8c5069a35646b7131a5cbe3e02fdeebed3172525416a95f8dc8e0f03)
(br 95
(k 7 11 0x42c5cc5c4c6170d40c4ca2e4fc55a17315484a61655cc4a597255c8e07250b9246ab4f8b1247012464fd292ae173154bf425e16204a18684c556992625ae429d1235591345eb6a14595b26a3f557234f89fa9685a5c505572381b540a9adc864640c4f94c7ed6e631b091d6d162b68b8d93727f0b8689ea6e22e7f5b13e56d171b1374c67f0b5494146e0707)
(k 9 15 0x34d8ec1123549a685b544196e4fc34eb641c35033d860a46af21a91adc608a96aa7cd62a451b1c9f0d360925304fd34eb63f503919dc91a0d571f20607b90a1b5b0fd4f94e3609f2fcdc416b641a6ea90d39f93f4e66f0d85c1c27e7b8189320c8fa7e6b21a6a93f3aa527b549374a485c34fd24281c1d2e45c8d9aa60c341ee0e4a51b5b9076aaa55e2dc7e8ada2daa5ba940be8b6a9461066b5bcfc34cd68597145c1c5190649b046a8fd3554a26a8360aad8f130a92469fab881883869ec819036a9fa27cfd41aae3e106358f6b725c6a8b73f4d55284e54ad53f50645c992fa2c869567ea362bdaaa98990b0f64dc4093a6ad6d1345829a7e372121e27e6e1a73985c3491c0e0ec521a27d0d6a8918c7518a348d3e6b04f9ad46ab8f88bbf42ad4ad50409ad4aa321ac11fa51982c714247d3f69860a84a511f52aa506b71177ea5e260a1234a69f18a20d4207769cfe1a21a509bd8e26f3f4353f0b21a4fc41a7eb697a068b83ae435469b061a294c1828c734c54b262613282c8482a7e464fd5b23287c4c6ac8c0a937c149c9aac9ad90f89c3415246c16b6c740cf64bd0331c8ba0645cc77e9176a9036093f0d3638c986b06d60c7435a64692c1dc812a53246b265e4344bda691a62a95b9ac44daa81820672c1226d52b72f868fd4150f3258e7ba591740c31c8127e323f8c714286a7da61538ca053a10a40942c752b044ce2e44d8efd08548d3e10aa12268963b55562ac2344c95246cc4c5298c789c3c16f21ad8b13049ca6f07089236a25bd6e1a27ca962c14ad98e8187b548639b42353f3511aa9988c10a93e91b31868810fe40a7d8ac90ee8ba0615b42a34fd6393710337c1c31aa6819ed524dc214b75b4fa8636a7)))))
(br 130
(br 100
(k 8 13 0x11717e65c0c0fe3347fadcd4f6b31823e8952144d582b32528daa67a2a4a166994254998d8855891b3348d9829f0b130636b39a9190c17dc8c29df666c6e060fa4ab2c6598c968cb2fcb326aa79ec6e2e7303dafc2867a66becb38d8b340ca686d9aa5b1765865c0c9aacd82ab02e8fb3e90a45860d452a54cf4a89432d8b8bf32e06d519a528fa41c8f9f6c14a8c141d4229b492845263685c1c50adc4e52ac159b1c25222e5ecb236a74c92a16646cb32370731a7f3916e42c7b6a966272fb139a7c2e0f295085f94e1f566b7166cb12a9687194c1d6212625e869511b4ace5830d)
(br 128
(k 8 15 0x25e4222cb38782952f2f43c6aabe2f431562ad3e0c141c5fb2ea69d2ac22d9660ae413ec1aeb5642304d514a54b2e2e1967314a65982b96884da94d509b368a720c9b4eb042a5a64dc1d8f331265ba729790747c96a72b35258e196839f4c52cc2fcb396d4da24b457e0e599cc598b353ce42726f54e0e5994aa9908bf2866093d52b2c2dca99eace2f1b136355175f9174a8d34f9661dd1713683a2c5c936698cd53a7c1cccd3daccf24f49cc842cd3a51983355284d96662a871b1432de5a46ae5a323)
(br 135
(k 8 13 0xbf156836a855a0c63a1a9b6090d31c41a2c86a6e0f33166459362cc83a2c3456e60a6d726a8b347d57231364b5253557e53c4e52d5cd0c5b98253d56639732559c2c4853e2a4d131c509a29f298c7046c1c54e6ac18690748d426294d4e50d51247212a691b457e2146393ac110a2d73750e730d20f4926ea1c85360b754cb429d0b3516e3450a20e8560cf4318853c89968d242b2b9a1c84295433959c6c589439089ad3d3346c5c92e6092112eb952d0e2e53507286c18691b286b90c1a8c35a253c9096e86868adc7f5cd0c53cfe57d2f53c6d66cb)
(k 9 16 0x5c9aaa9335031ab231218397f1b42cab172485aa23f033358e9b0e6668c7355365592541e164849ba7f257dd048f9f6d30abae646287212867dc7c2acb9a69434ea7b2360826e0628d3f7dc7daa0e7212425cc8e0e1371f2842ccc623495215a226cb35293c8fab69a860bee6ea78ddc4284b9236b786885a858e0e2ab29438aa441d3f5485497d2e2a50d579074fd8ea110e63ae5f64350311b529fc91921529f683cbc4b8fb638a1c8cfb3f85ca1aa30a950b54de5bcfd3629a52983030af4bcf70d659210da25c7f4eb044e97231c972e65e304992dcbe2472557a856632c21691cfd4219632cf64fd4e9d90aa448cc114260a953648d4f2472f4fdf6534c129ea565c0c4fdf65c84d4a57dcfd2f4d92f1433327efb1431b53b1c8584bd234ba76421b442e7e97a469d608b911b26afb97a9c8d9214d65e2dc5ba742eae4c79f97d42b333860c844fc498df0d15f86c85f7070de12152b2d5f3310786929598b70b35bca67f0b09522e4220e5ba84c159c8d06086c86b626d8283ccc97bec8395f4d4b753c6c9193748e16354b92428c860a74d591a9c6ab4df73f0a74e8c14857226e9b1219bbed8e26c60942a78da953f39))))
(br 133
(br 100
(k 8 11 0x3553512ab30bf8cc0c59b1c5093f98c3498a6a31cb3968c7436262cc59cb5237e896a0496b5441cb396b1e7f7125a8d896a04d59fa06197373545f9671b9a8b32fc4fec31386a646691b35452966cb9691b44e1a2fd49435faab17e43d9643486acccb9788d1aacd132659aa2969560c34528af8997e25d962948520d66fd9a91b2dca4bf48d9aabf12e52b2c102972bcbf7e9ab13968434c75b92f435828dacc28daabf282cb98c5c356267d82dcd6c7077a7c360e41ca525ea7a829765850adc428cb3561a3559b311fa81c8c6590d7e9aa970a99fc1d7e25c66aa4a10facb10766a142849fd85499694b86a644283fd0c3390a5bd3d0665899a4bf56729)
(br 135
(k 8 13 0x2628dc5c8dacc63892a5a99688264b72156665c962e0cb92a128ca631713659b1e9aa51fa46ccb03facd97494de5a32cb90651969d9894ad131ca48b941917132d10ab4ed24cab392865973170b7215720f3498daccc7a6ac4304cb3f5564952d5c8b332c7d996ab29a96820d6ea592ae62e2c4b3264c132c96ae537688c109b60becb3879a1acd8f4117e5991b31c2c63655afc2549b63bec5598e8d94933acdfa24abf1494bc3457f254eacc17f3127e4b3713e13f315f8a159c6d3234455a6c7e87f25d3ab36084baa4ab12f171025587f8dacd9735196262fb9f8658a97dd445f8a565cc62e2ad8ed5)
(k 9 14 0x32cd53f4839ab3f25a2dd079f88cb2e6ab306096e83cfd0e1fcbf17f374cb450d0fb928fd32e5a4652da68fd3044655e5fb2e6a32d2512e6083faad4afda0825d315fcb4278fefb6ac5c43450c966e18f257d84592a6389959ac65a294c11623066ab38c82665a9292d52d6422e9fdc65ad517e25ca57e8a52cd96465833532841d432d27e2cd5f19ab89ac4d07152fb2fda62cc2ce46b7166c1197311032cd9660c644ccb445e5b25246496de0fefb2fe2e3ed8efda09d434c776898e819231134c94f94a5c2652997becab598d51f64ba647d9aa9bc8d1926e7dca67e142d532c89845c1e530d15e26516d10fe2955eb30b78c88d152d543941354b748d322a4b33ec50b544094b0720e59ade533f418869a22330d34516819193ed674f20686a0e465962a5f61fc94a5c86a6aa159cbc1dca1868fb68860a0ea1182fb63886a529710d4ca844a65efb59abc9aa821ab1350d37918a53045ca1ab78c825d4291d0c285a70715243572688a5354a31466f50cdc548a35c966fb94cfceb390b30b34a92550bedfa51891a32b3608bf28c5f9237dbf431cbf5ba0e45dfb414691b43496a6e17f0391aac26d09584d196a042cc69afe46236bf11b5fd0e5a11b68a352d2866e495f7350bf2cc5997e5f20d3a3f5563466e56c832ac4e9fabf26afb8b9451454299a81d8d3992d05323ed1b26b1918224afb638306333f5ca374d1417dc5d4a9f)))
(br 139
(br 100
(k 9 14 0x6397ea110ab3166c10775097ed514f2f06090a99106a159886a526d53adc294b3103237e8a529cbf25a44c4c2bd424254e146815fc8daa2cc5094a17e995988131d2f53bf45f8a553b54284b396a522a42fd324f54253a0646b7a59ac17c51abc86b15fa12350abdaa2dc2be26fd59881434a6ca494a1afd1325096e51b557e8b09ad5d66315130aa4498a3fa9c36afdaa2fc4194240566214389435728d7e2054f230ee4392e5195e2cd7f137eaac17dfa2aeb61fb2da784cab65f254ca404214f33111622d324c50ab35f92919a87cc44d54b868cd98d6d4f1b0b6ace52027aa67f611533186846a9c89295461665f93528d4f31054a157e5992a4f54f298d829e9a86c65823042a54e5094b2911a548a35f89a9cc46b344693f36aa54f316a94113f3694b3524652ca4c509f50646bf1524092f368c752840c8c40cbd82a7085948ada166a284830ff293393529e36132429948113273134264ca39902a797acdfafb1fa409aa9691b356620a97eacc54945586269794898982b5182b12cc60846cc552a713154adc40a524a61a2a41dd8aa56aa5e5e24c4c63699a9c356869787889a04c12cc234fd46c30a02d545a94409322354aa9161b39330fb6189941a1a5d5e21421652a91024c4a0d0e528682de83436aa5d7ecb)
(k 9 15 0x48c58afdfa2fdaa1524bafd6e8b1572be263f4d55faac25dfa609aa30433bf4d52f8d53f5253f8c135686fb02c5358cd0d5e0b76aa5d7ecb123459562ad1b59881a5a9725a4a4c52cc2fc3632af6582849d2a50e0a133bf4d5152cb4b97c609aa7ea86294b38d9fdf6152fb055c8ca6fd0a6d50fd9288559c6c48d168dadc54898a5ab72a52ecb5f9d42fdaa0812e682b73f4adb551630450646fd20691b55568d8fd06d468d1315462cca72a4952843692e8d7ecd42794e3142050afda089fa752f282fd0bf284be598a153c6e6a9914e12529ccf417e8b95054620d193f582a50a7408fd608548a74094335a88bf26ab8a9e622e48d3145398a10a8d5089691aa152cd429ca19abf682d57da7ca18fd1fa5b9436aafd162fc7eacd564c450e62bf0a7988a1a9b2548442cc54a4b492d0d4d588abad279284429966ab38d84594d39a94bf25c989699ac3415ea54c50616ea5459314bb5462a6214352a5d725361a14b5114b316accc22d5e5f925485350f246cc54f1b658ab3f492855c95fa4c4a0a069a9914d4c9257e99653582b10cb98a4a7ea9a304cb08192bf682a50a4a86c7435fa12f0d65899214509b453a24a5acca1a6253a9637350a9928a19a8204a53fc9682042906635093f53cd46589fcd54ea598b55f70f0b7081a5bf64a16646d970f9e88ca9432d064697f572365591a2ac8cb2d4aa7a695b2ac9194afd1133f4a5adadc25c73ad85397e59bf69655a64263094e840a5d8a31481adcfd528fd4bd3146b2e822fc2753260d2c5f9462ccbf7ea2c8194629d8219ca37eaac2bd4a43cbf4e85fd14ab46b2e6a14b1332c4bafc25c4b89752a2d970f14b2ae82143358993527a9a9946296e255fb415f91b53c8dab01))
(k 9 14 0x8b1fafb0c13f54f1b1827eaac80a2644d468d91f44cbf29dfa17e53bf47ec4c4a5fafb9faa4808a6a5aa9215358da0e4658208ba9a0496c6ca4ca56e29d1314265226458671fdf6812b65387b282ab89a03357eacc9b9f655830556a7236bf25255a36b30fe5f98a28c60c64c553bee9a1f71b41c59add9b0321a09b83c0c9bc6c41e07015090721a47e069b69886ce48d931142c186a7df626a2861a819acfb09cb05318690d6589f0c186a9df71b648435218da9c2f94e5449f93f53cc552262a109f98a9e1afb14390818d4f3186b2e1e1a64c5f6a91f62ac969f6a986b2c7da1ab908b83855a54b986afc63a0612e9b1ec838f62a52efb86a8432cfb869211970d3ee0e89a0c47c5cbee0686886b4e4218e81a9423e9b3ee073f50ce44fdf61f438a548d638fb52c4be9652ca97dcc61a16f035f91340c839334b94b4ce630d6590722683b1d030f62067b22d2e1cc5392a973ee0f0d50b26523ecbf10146992a70bf3149b3ee128788b26e02991013c88f9c4a17eaac89889a7f295090f98aa4808f60a29f4d84da7e362027727c6284bc057e8b0a153887a157f1b1529ca0241d014fa6d3222c4a9529b4e65227d0143c69952315171355c8435a0e1a6629428fce450a0e8fa7c264a362850a7e0e4e541157358fc053626c94b24358994d9562ac559ac629358fa6cf3015f93927cc97dc0e46d5)))))
(br 106
(br 105
(br 99
(k 8 15 0x21a83a4c86a26424a78faac41d1356889a950765adc5f9962fccb14a60a9e7609b54e9b2b26e3d9464dd2b47936435035f90f53ced3e324958d6a113a5488b2068f52b2d6e122cb26c4890f528911428560a9d571d23a928ab2de3e29c4d9257daa4b79fa0e2dcab0915588f10aab24e76a760c144ed1f0e6499255bcad1e24c8b83841e3b4b4ec8ea1a4369a94a0b2b073416564143e8c1282a539cac82a12868b75b9da7d4e2a460a9c87105958c12963e9f4d8890a92b56f07212838236633b87a95972f10e23e561828f4fe262de0e7d889a8c479f6a92ad8a0b747cad0727f1310f3d8de518929ed1efb568ab0de87846cc443d2f989bd1ea910f55ab423b3129a96a451e4ecab87a9596474a114b3dab57f0b)
(br 129
(k 8 13 0x2ac2566f658ab0ab8f87b8392f65a5c95a3e7da7d5ac904dc8cde10ba79f6975490947c4053284cac82bed3e4052111e8b14a406470955b144f8871f69f4d8509dc4fa6c368de8f55b0422cfb4390920e8b21afb49823aa547a2d56b92462b616137234fafc13f9d95a7b89817d433f41c50c4d1f418a91b5092d26f1f49d92f83a268b4793b42c9da268b5f9291fc4bafc2a69a8f08f4369a18d0d83cbd96b7)
(br 134
(k 8 13 0xbf14ec117e3ed830521e25d05628975c929244a115f94cc5922429ca9c0734fa854f1d60aac658975c9315357e28c23e0aa760864982a75589fae4c143cc9438a713745a127d94ec5262bf047a850553b053f3b116959f62633b3ed3e117296589b3ec87a9c4d95b4ad4e5349b17ca77da7d8a3ec8943c4b8a12572183a4d7228c21e8712b9cc15022629ccac8764a9c26d2b5382f93649d3939a9df69f60cbc4a817e7e6f23c89a1d522a2519bc8b12b4bbed7232c172fb53e5241cfb9fa5c6293164a3d5a11337d3d561171d23aa1089becee18516ad5fc2c848cb091ad8c18f9691830595a7c9fa622634b359964bd3b2d32941656a95388392f65aa495a5a4089790922b9216978648a33f9d8710e6919493f89ab516b7)
(k 9 13 0xc904be0a9353b0423e85a5cde49ae4478a712e52a3d9214a8f21f3165aac48c91a5d724bd236093b0ad3dc8d7e20f2f24643d4e29d56c511343d4a83a4648c8e95b2f4bae452887a9596295720a30f41d1356adc9d96e0e6a10e689ab46f0734e95ab791afd1721055c8d4e8f855937370a79d855a849b80c7d822471f43c48e6f0962880cec24e84d6cf614d5b459094dc8d7e315f611f9da9c415364fca5105adc8d4ec523e2851f2ad4e425054db0487847d833b828ad9ecada2c9b91afe4229c12f1d8092384ab49182627353cbe1e55c53cbe1248cab82b144d8a1538a7919398784dcbcfd84847a6c919f62058a17c7347a9e0ac12028494229a9dc3c2bb3148e770911f4e9830553ade569f25e4ae1606f47b2c2569fcc61e8993f06998a3e16ad648ab42c83a46a120e1bc4b4de8f85d4441d26918a11168f8590f4a446c1421e5b0b7dcfc82a0e91c85722630f14e83a272313f4b9134ad49478a54fc95a3e630b13e6595689a0e20f3f0de4c9568f85c7448e92a8c1429e1e48e0e25e6f41d231165389f1bd373f82c858a44d07226ad23c83a1e89b2c89a4241d0b484a195c944ae628ea4648e26131a6a532b8392b23f2182a9d6ea9))))
(br 101
(br 139
(k 8 12 0xa708d54a3cfb09d28cc6bf05898d1611a8f54b2443d6e54d922ac87adc558399bd52c9479b45688d11e6f548fb3254e2a2a91070f08b53b256e4047da4439cc463a0654d3d0f1528f55a244a95208f98aa59225b2b40813d92ad2bd0e11a62abc9592182a1e11e7364aa45698a32552a318a7d89aa52c954c0cde2bc8f43c23ce2c919237aa447a8c3169e47c0d562a44188f193294590543d534311e94ad3035ba5c8592b378b742d062b5460a948a626f16e629034795f415583150f2f11a859fa629526f162459514c5528f18a3195154abd9211e45b248307ed2cde2fa4464d041bd5a49d93317d86f2ac4795e632029881655e632de867311e4b53d4858a25c54ade6223d31998630d225c7340952b7a1a0e1ea5)
(k 9 15 0x1930d31c89a0e2fc5fccc2c4ee4589754bee1a08f54b2463afe3a20eb111ea9829211f647a1f0d083c35f68287f23d924c52187aa42a61ec713109e31917078693141d8ebf9da4c3ee1a1277dc36621523bc341930dafc0d2e4c5212a47db1c47c0d4a0da991333261a8989dcc44cc352187aa46494137c0c29454a447e95262a24de294b12444ee1e8953b1e3a266c70df2b40c81a2495a069782aac4365a40d7e40ca7aa59243c64aa42a49122d930d06f55b1c24f415f993038e90d1164a458a3d532b12b4ee0ec7054c9d2ba6c0e0ab71034060a12ead40df62bc98ab4b128d03648c710f5498e2b61b4d10f4690d2a593310b124ead8698e21b0f41499a56c924efb54c1d2643414b3b18e4286c3c4b92b8389781c14828a922e1a25c8b41e06c95bcbc3e852ac4b94790f4155e49409e974ccb42c32d4c532c913292847a66630f1293f662478ad4a50f4bbeca198a0e70f41461162994784c9fa10639a651f0f98cad5215255a3c4ad2e41494b260eaf15e27afc25a774b92d838c998a643249e262bf3bbee1a25ca50b72c69b058186f4dc83856b365abf12b5797e83c141f6a20fb51929510e743079a1d361213339aae630f0a9478a35f8a90e6ab87bed8f0b))
(br 99
(k 9 14 0x9b0c149afc2349b21498b366657d4f49a9c8292f4b453b25059c9372acc941552a30bf17f3b499295b8c92fe2e43c42d0450917504de26aa13b93623e1fc8d50cd4fd3154ea5177538628a17ed062ec155c4c60a0e41ca32b59223e9b10662936c182847676931264db057e4148f97f172568997e6f55c0c2569b8a592a3c1f5831325a92c1d26043a2443b054264cdd460a15298313559254dc57aac8390960c1536037b2582a3092a269160aac8390910348c95829315613ba1ac526519ed7f0b09b2628354881a955a2a4629527b15307136c14f91b47d0321b311362454e44ca7c6d42a511fa898a434a3a6c9cb15830555831ac4569b427d5a890c639a9454898aa41528732662ad368a7448a760a0c418c62a4c53f51b448fd608a752aac9a88d6484fcd481325126094aa38b850ac44c48f3989c91ea589ab45488f5697e9b1475f898c3ce689aac5298218339324ad9f8c91ecc15fa8e16fb)
(k 9 16 0x43c26e6e0e666964c5ada87091237ec6c8785592e368a27326e12fb21280a1e26c538c5849cd3e2dc202733cb151648c60c1413e45cce46ab8d83d93655c8c2dcab91a2e272126227d824c44c8854fb05563062649c5088b4888d5686d41d9209136c9d57297d92d474265264fd36305474903a9364c557472b4c9998b130529193314c913262ab15a4a53164a4c64a8df6951625194d4fc4994652d2d41cc53224c93a8d137d9dc83a5a244aeac45ca0b518e8cd12250c74c99488db2441c76628b85c3491853b24c605fa1cc4971cc2989a9faae94497a2c8d3e13e18d92fb0fb4a898a82fb4fc8c3252a24f1b42cfb408398915064efb4fb042b42466a40a7df697518fb1faab9014c5218d96e55d1b3f4b7458fd0ef2728290a6289d5c98c6c988cd48adcdb232261fa732361c52247c9d3ec155c5c4d9264f90b2268e8ad92a2c92a3a9b5b91d23a9f0fb51c5c24cc994a3b0b08bd0e76859094d9212832945add2e324b72822824cced3613ba0add171d838b723e8d933506421f73b92a7cc911b192fb5185bd0480cf441cd557170951b64a64c2c4292e4894627a9986d48aac9b378ab26d322763255148a4cfa24c9dadc5baac2dd569da6e831d60849636859f6a312123a9ac058a858735ba2c4c922234913153e2851620c91608c547cda1490da4a99d23630cda4b25f6ab1f63ee825045bc24398cefb4889fa4b495063a08b2667a2064aa10a39aa831f0a399a12c580a6e4703))))
(br 100
(br 101
(br 139
(br 89
(k 8 13 0x9762a1c89841ac5fa1fa872de3628258bf4a942c2174542ade5212e930a32a91b62a1c399294bade5e5f0fd4996e1ce1a14e4b9cd570f282304b21f696a832752ec228c9125ca9988910daa923254a169512743ad42a4b215285cbec27dc491b3ec55cb47e96e25d8a2c53154d3c868738dc3c458b617499988a9315430b753a6cbca20e6a4a9e98d4c86891969fab104ac3498a5e6d8c931549fafb0d24b4fd58c4c8d8a09854639c2ede0c7192dcc518b3d0b721e5e184d2859b44047dcc4d22a562859f485962fd14ba995655e371d42a3c5052e3ec1fa8162d047d951174ad62cbd0e23c84a649111e264b540d046092249d354cc74c6af)
(k 9 14 0x39a9d0d0de5faac538915587d24442d6e54cde7354a3c4594624d435488b0855191649aa63617ea32b849ac4a9126a712954adce608d49885235461b47d23686a94797c5195a1cc7da054e22c53a056e143a284d3f6a6134fdada055e2dc464a340a62b52bd1e245310b639a074f43c8f141a6abd568908d458bf4a9430f34d15efd4088158439a9b670a92de5e16f415f840add5f430955a95a548ad2a4b739cc65215244d6a6f0a9a1a26b7478a6cbd0b14e8108f5a839a3d525693353cc4579521cc815ba461a2668f08f48c2c62d0423d462a4c599a074d0c540952fd55a5c548952a47e92a54d3cde2a65e1f7190faa957831487bf5354592aa714331952af8d88e9622c4d263116950b09bd22232853f496d8494a334d589354f54d8086f1270f3ee62a947842d22951225788ec04858858ecc51ea955a942fd5624e24d5a3f4fb0d3b87d91eab21211f4d8c8318be8f8e829e4e85d2447c661ab510d282a6c264e2be1623aa712eaf7e9f5022fc5194e1cd7e29cfa42d5b45039cc54e43c6c49cb131a322827d85a3c3990e8792f06339ac50b9dc352ac1))
(k 9 16 0xb323d290a29d91e4ce524cc3435a62256a54795307fa7c6d6615a23d6b311662d60e2d69ab115a4c5195ab061a9313136a3694847933530fb295991b166a0ca6064a54d1322d4992f8e62a4d39dcc42d60e117319dac61ab718a4054a4c5014c94f5a887ab457ad61a44d5f16b4f14f8dc3d66226b39bc44ca537d3cbf81aac404da30449cfab12a611f538090711ea51f562a995894a367f11d5a9f68f0609634f9588f53e3687aac8d842ac656b70fe2a47f47881257290b53ecfe6295269a3cf60db1926b1b4392b5bcbd661fcbf2dc2de372f16e2fd571d8183daa6b507b4bd6a1a42d64e7b16e16e99598b341d6b2f40d843e93b4a94983966b10874ab061b05094ab4ab4b8b52943eb051e2c25291b43e629916223e62fb1314784bb148f9b8a8c74fd94cad522a448abc4c4c1478c141ca957cac588af3053223ca4a5d6a24c2667da4a5c2767d2d51f315482d6622d5828f276306a6bf4a93c585325a82533337abe0e1472f24ebf16a8f989de1a0a9204aba7a5cb71292ae622ad82bf8188694f94cbc7ec3c4a52e8484b8e72f43d32b71fa127499e60a2d55615a25c933ed3e527f252149a09f729414fa414a55a8c146c3ea5c899475254193a1e431224b51d3eb4c5b9cd328f1023ecea504c14c8733dabd670b))
(br 105
(k 9 14 0x23cc72cc60883c348f5690d2a460b1c56a9a8b21a638ad94cac7ea5e0fac760ced4e932b63044798e86ab4999588115ac721a8090d95a6e8f1314055a7e8c72730d60a9e769f1324a4839430d116c756881ca41174b4ac52cdb3b989830d5381230d3ed3529047c06a69959adc3f58a256899dd5a4347ecad13478b73f447e062d61ac1539011faa72731359aac5193e5592f41c4091216148c34fab711f4acfb4fa0647449a558e11997a561ac153895956c141c8491640d2b3eadc7d8fbb08b753d0913e4350efb4889911eb529c23c734353efb60cbd6705152569464f9132b56e43d1f44d5628d0740c54adc5165622d029f0c13f53eab539093f429e0a848b7898a744dfa107439fc12e569fa9a04a0ca4424b529d82265092b56e13e43c04a77eaad672309f31d821fa8321a63c1c63c4d6e44d5628c22d1e7eaac23e5e7ea7d8a20e5b848d314ccdcfb4f9cc4ad1341d2e22d6e4fc342628b86897cc44cc1d5225f311f6c14fa3c7e91e89aac26260a3e5689a0e11f3b4a5f6c75685b90d4f9cc7d8e641447a64fb490733f93e1cc7da0f2747a0c6381f4eb2747956133274fa5453dfa53d053e8c1252fd7d97c3ec999f89a90d9ca5a6125a7d07da2a652908b9c9faab47c4d670b)
(br 99
(k 9 13 0xbf29c2de771306f5195a182935f92f1473b53c0c5392b14f1b44d26226a7ca48b5bacc8991b5f95a44c21626b3459352447f3f4458fd44ab54eab13b538bf29d46304284fa45adc2dcfa1ecab53c6d6616eb317e8494ec1818529671b27307042aae32c17dc146697e14aa95184494afd08555b06262dc52a62ad11252a8c2b5064654e50ca32ad7ec18191914b2908741cc431853e63035593151c6c539062b4a0a9d1244ca752bf429a838c88310651c6441d0e62c17d88b52cc11562fc45a3e9696bf45b957030ab6088f2adfa29e7f04b41a0289a3c5487ea0d424897d6f2b1527e96e2c55b25501438ad334a957823ca35499a4298cbf1b2321532915331163358d89aac421652106859ad05fafb59c5c28d1e30460a8df650412b41379f6a383860a4c25a6f83982a32ae260713d9cd13094ccc60c266e45d291edf6a312907b4ace689ce5f6ab568a31ec8bc6cfd09d9f52625546c12529688ea168217df625289d0527075f8878fb479ccaf1828392f43ce69511628cb78b894bf5f65f08f8b860a4d7e559397dc4d670b)
(k 9 14 0x15ac123efd050a92ab7ec2c7ebec4cd23559467dc6c918fd20e0bf297ecfe1626228e530b1fa8dc8df64c433533230fb91bf556a91164c55641cc182a2641cc17d88c8b7949fb3f05f518a7a2e37312664a546525297dc1c276933e893a4ca34ab06170d2625688f25dfa8d881255823044b9830b09f2a66209f93a55831b51891bf491c6c7ea369321a8da8c23e3212b4986893c6c27e3673988504e69551b05f612639c6c405310b194bee361164fa444c94248a8255d1b4f9b5fb2313e44cab8738da7d0ac155c5c2468b2ac4c5299d81325f369472985836ca517435b90b0bf170a9cc466d25f7238d88da1a8589f56a8c40a1a4d50542c89c76369323289a36264fba68509bc998e8930fb4fa155aab608fb0a0ced271d83c0c2dc45aae2616e7d1561267d262855ba663624e83bec3e842d25014c81cd2aab27df71b8285bca4ab08f7e8b745847a2d571309f5064e283350b12fca5fafb132478938fe214e6ab489274f81cd229f0858e962932f89315c2a4aeb127d2a80c6e2e2dc40d6c4a5321fb29849ec7e8fd44d6e8b12a839fafb09519b493d83f4e69f8bc6c244996084a9cc0f7274abee365049122622e03357eaae464b49891396a3c96a630d14917d133e99a23c571ed5b290a5c750d12b2d4c92721b314a5f70714f8b92d0993ec25c5d2327a488bcb6264b61a524a5c4d562c34f286a797c48d2652fd2921fcaf286ad97e2e4a41ed2b31a7c6e16b3))))
(br 130
(br 91
(br 101
(k 9 13 0x12b40881819a2b52062161a63ac43458e49cb13461aa9286ad8834851625e632028f548a0a3e0611a9921646c6c46ae5a28921a11f438b929436562cf27253434ac2d4a947cbe064050f34c87890a352f8bd0d031025251a4853294a1b2b68a5c4ed8e2c41bd1e234fac727aa6b46561562a617174ad0622d2b08d399071710620d5e2e61e97b468608f4865ec734423d8f2b69894a7251d3d8ea568f28631e9b2f81a94252a99589320c1f53a52b4d8e2427d20367049b1cfb2b6884aed69312b5ab4c87a56d186c1c264a59091b1732b1a70b408995884bcada216285ca48da16d114e2c5a35f3f8a3c0d1b1410f6d12c69f2b2561f5622374f8ec5c409622c53225a95a0da30b4791b29e95897a192c3da3a588a523cd1859ce1e11242ae45ca822e656810ea80a64d1102256814854a2757248552152434fb2b68b4e5eb3)
(k 9 13 0x7b22ca292594a6c92a428baac8b9170c51ac5f1f5a29f5187d2644752258a432524e4f963170489cd274f962d159c6c948970a340b062e1729328ca1a0e1a49529252830855ca532327e215278392560a4c2e53ea368825d2425a0c8d97c2a692335a32524b2759c2c8d836a4b43859662cd562470905b408db2524a91a3e8db453655d1b217432162ce3648d1f4dd8d3e48d411373f1254dcee3b0301a25faf89db44df0751887a6c60a4c296d1499470785897a6c418d108368b043e956a54dcae0622c7d34497c0c274855c891305014955653cd14942c69b1741cac8790f55c2d66c721a2a446a5cc108b40952a5478c723aa98f811f2563c2c47a1a8b8390d0a53061e14ab94a61686a3c2e5019d92f404d71f11651e9651e1631d4514b2d132639f4418c73591e8d436570768897c3441cc186c74909a23463e23f0f4744fb061b3b24268c8d0329a8e847c9146b44274e6478fa9fa2883a3d1f94897a245154d68c1c2453e2328549b061b2b53845c8c918f623ed14369a09f8fb445463b0d60cec496064a5a24ee1b0b5f92747d2f092a7445ae521346b643d1f55c8c93a3e4fd1f3d891978b90fa47d5645a442054e4cb063b4b063cfd4fb59410a7294755cd344c98218f3f53d23258e94d2750d4f83e8e73d1a25293a3455231cfa4b0ce484d154ae65f2b1274e9722948324e5f035a169e84ae5021f4994245489da4c952242492a6582054b1cb992d1d0f18e86a532b68c2d66d3))
(br 85
(k 9 15 0x91a7e3e538a55c92b48c9159880a5227ccd3dc8c48d52859362464e29f0b47acd7e63c9429d4a47c8c9534f598c712253cfb58c34629f628efb94c8ca394f49e2e4589f14948963477d8a92448b479271212168e9b4cacd7f1b23e245f62758a47892c648ca143191f273152110a47cd53e3ec92c8c9ea6b1b5989d2a68ba1e8e92726d3e859f6858688111e6d2324298a3186f47a7ca79519d8a79e9252aeb9a0c76061dc4fa3ec520686a3c47d0d2d4c54fa6c47a3e86891873ab9e50d3149da3d3ea716a2d5724ad0f48d4e0bb5324687a3e992d6022574726b2392acda61060ff17598735f9364649b1398e90d9db4d4e29cbf284a3a6df6851411f73962869ced4e2fc9aa9d22438fb205369d0fb6293653d1f43c819a71d53a958ec1153548a92fd0f868950dea911ab163847d3e061fd0f1521acfb3145195281a3d022a6034d448908af43e1a42c6f95a0739086cce2e95a064344798a86cad0321e95c5d020a915ec599c5e034d4b88ba3ac520610a5469f1d8ba3c63a564ac62c762eaf1174791762c3c628c587c848e94d4698a153959255362e8f2bd5229d8f015282bb0b369198ea3cfb0afa9a66c510a8b88ed455e20c855f89345e1f0d2563c94a6281bd171418ba069f1d0ea528ce4762e6d4781be669ea157f0310d26d0a3145921e6d4754a2fc62c3d3ac760866cac5ad1c276530b10e14a42d1d40ad480a664e46d2b45c5a8c52a62f1d29a8ec2c8eb0466ac69e8f11b8b94f85c3d66cb)
(k 9 13 0x42cfb09f7d87b9189d85854d3efb13e275270b47acc4f9263ec9b1ee4614da3a152324c4793a49d0a9f59c6c34646126911479693a4861a9f7d83793e459062644fa15270d10649b4493ace17070859f685133485f608f37c661695868505f617e16b3216505257da4c5986f81a6d3ac115212b52a3cbf3044f949959258ec1c6082863a6f83a8e1620c51a948e97ec1818a31ec52c6c54549548a385c1cc17d848bec9294e7b10f8d925215f68708ba8f1941cc195851e3254d3e36931f68797e4990f0b59b1c2be2e11e3ea94de434c129452acd0e4650b4343f91efb2fcf6093c35825990d83a4c4788f2a30d60831a3d67171a2434ee21c6f12ac18b860a3e0624e96a4a8f1fd670b4186088352a3c52abc4185060e3ad2e5e7b13747852e0e7f14a599828f2c9272161667f92d3d069305354a8d478af3e8c1869be5611e812cc4651e57a9431d7e2a6a90fac729aa4c35032ce5e7b21a15263c2e0e4348f608819522158e7d1538c91942d8e818a7d45528f529bc638b52161a0dec7528c713a42c35822a43eb1c49e52a8c360e0fe7d59a4e3a11a732cca4c3452873598df170734798211e733d9670b11e5261a23ca790bb3b1d4a2750d608a8c360e0f34f59a4e1ecb)))
(br 91
(br 95
(k 8 14 0x40d34fd28703172d10b5928d12d6621c447a4426e928113e48b465a27c96a4a8109d9392da3a1eb30a1a0ccb988811b64b03196898cb4b52547b4682990d140d174ee4a3f454a3cd1436623444bc5c8b88341d493aace5a2e48122d03172d108f3e91724a459d53ab3a08205271710247c0c27c9b4091e5cb44116838cc34938be10692a3cfa23296a3d5ab3a6ac466853536a19b60645d522da50c9ba6a344fd36cd6888191386a2c4b59669aa42462e84848cb53228649e932dbfacd5b292524c9a62932904da04b1a48ab4a6268b14b49d22409632526294893a74ab2b65890255cb452d2283a4a8d95665a4a65662929da5220e634b4661a252b509b17ccbb3d051b24e9dc96060a940e626d16753d02868a35c9137ea5c465222e4aba0b0452e5292848cb42ce917e8fda7a4b4193a26167a5ca51b2face2f1d)
(k 9 15 0x536129b2268390751844ca33e8a568ce452a3a949cd4b4d94b598496529b25eb38ca840d1a1a353621d670f09b89892c3d66ab0af29a98a3d0610681819a23148f4c5030c557b1cb355883106a9106d121a16a52a3d5263966ab2564bc818b894cbd66979684754d4b94d52c5c959314741cd1f4d8baa44b8a93796b030979be2e55b1c4795629f294bace322860e74d47841a9439a3e6211e97295031714ad107d08f39c5c98b451ac711ba78972ace6b387b2c68a8a2857227f4d868a51a33f94852a0c5f14b25106928be31d4aad1255285497c41a9652d112e5063a3451a282c722c812a45069a96b454ab94784e63b0d1419fb1c31e8294b46260a18ecfc8e96b0d052a3ca1a0b1c1074d5288f4c89fcac469422361b3994b460e0a598a8214b4d40c0c131a7ca6564c54d4be06a903ea768243c3093b8483e964811314bd2b308fa6da0a3d4ac71294c92f43c8194d4a6568f52b459621a639f481048973391f69e92a827505cd3d16ab14268820491a7a2d3a4254f56ca457672a093127f2d1721b53943d8f41439532a6812e421e828486121e959464ac7a6887a9e8b5589fa9e8b949314954121ea0cb44ae4a96d3496a572968a94496623465a262b09a32da68a7cc52d2863a13e812aca9ac21ccfa8f29642a76824bc4195a8f94a6566d3))
(k 9 17 0x41d234f889a3c89c34f681a2c3f67e4091628f0d21a8e9fb3f549a28189513c8b3447ea0ea91830337860c3460d7447aa460c0d3e9b1a24fad6a191e34636345177e95a11b4fb4429f4d8d9fb0d3d88b89f86bf52e5050345c48a768188ed04918ba0447892a3a8f9d85f8ba7d822b51d1228ea0444e3a56a2c7da7c4fb460e931413e93a21413d329d488ea3f51b8788f22e4ca74328be858e846cbf6d2455a47423e9a4cd1c549272a60e951198691b878818ea1445ab4f608325433c951e495414ec9c9b4facc5691e3ec6723ca945d0d7e9038d889bf44964e9f434f6095489749d2264d84ed064f1d06789833a464ead1474764a4da9f1b0ce89936fd5990343419e4e4da7c20c9e3f92733acd82ab15a87823d26a5127075084a492a1f3ba191d8389523a7d60a4d7e294a1a9a52ab423d4a3dbf424a96a7ce7070b94f8a6a7e6f56a8df63ecbf0fb2bd135fb055621ca6926439430f27e8787ec3d0efb12a92892a44952fa26bf01cd2afd10f2587aad66c70d1a089ba4c6093752a3c41abe562068f2be3a4c457cb463b04b3558b34bc63a1a6f0874185492b311175488745d1aa5304de2064742cd3552a55aa3c45ca95289560abe320e68f0feb30fe8321a8b85365a8f1fd661cc39cb5336381cd1e57b1ec6910ee5998ead7d8c70772334d869a215242d1d8e7b09e6889363c1c4a89e24c49a062e12a4d9be06122ab23c9363b057e11e5588149c5c478f64ad1752aa445caf52b44558534f652a3cab3983ed343ea761ce2ea510a3eb0526c710624c993c8229327355ace1ecb))))))
(br 105
(br 133
(br 91
(br 95
(k 9 15 0x46c30d4fa69d46196b292a2838a7ab71d8d835a031b29eb9a6c1423e5a828918e89194a0216aad06d8dc7662991aa11b204fb1d040c753a475422855ad5a78ad05f3a81be272f82a7682252831fa568adb0c4c8d9414e95b014c8c124448ca50507d4ea043293a1dd5a48c25c3c51cbc4091e276828ec9cfa990814e95ad5a4acc1054a4d536c944c529aaa1f49978a0856ca663730a6a666292898a4a94a64b356a036793883262a09662c74d41c9cc38f94d3f4a695b2925e929fa0daad948772a4488c3388fa509b43ea045a95a244ad36a3e9a99186928c35086d22d5ad59bc0c6a88b4893e2d445b555a0b530e6f1b16b278ec34479720d2b520693a345a91b3b14150952758e836d352741cb19278681b65e83a9aa12c6429074feea46d0349d63a6aa51a911425496b1d9492f0fa4690b3f0b99fc9c86a7c236368693f94aa60a4752d22a939150b727a9a3cae9fa2852d22a468da8fa688f0da609f63b3725a27e6280a0a4c48d8ec6c2352d48a3b294cb44174c350823c81a6aa443a8418221e024d9689f36a656a27c9121c4953e54c1413e8f97a4a495271231ba68b32450f27e5a993e89490ea1094d3e9aa925a246528d854a0d1e99469030fa50525378b324a774cc9c8d9059289887d92a664e9f25a2a63625a92a664f011499689998c3d3af9)
(br 130
(k 9 15 0x536032b12d30e7e18252a3e5642454b0e3e47c929494fd868f83b1c4751e30e3f0304ece5870d1015488f2830f0529f4294993693e54a3e9b2f8192d24696a570f21e6488f4fcbdf20fa9d049d0f30a3c46a4e2bb2711f0f309f682a5639074be1acb06d14763a1e3e64e91528a5276a5a3d0f2567cc9d3a27423d3ac117210a968da815281cd025914a8923aa4ae53b413789fc1c44cc95189ccb5732f24a9593929325a7c3d162944f9222454a6d84851a04a2837946021bc5f53c43c2fc9e9ed540a740df39a7a02a92124953e1d5524ea44fa1b460c74a48aba0847a46c2a5101a29018d9f424e9f43e82608731dd221ce029d4cacc0fac70ab31d965cd364e17241d1e852d455895a958e28ea540c9da8e7cc9d0f17695d351e6d9292f41e521258fc0c92c3ca88b90b7a3c7d5291ac7a0a53278e8c10b393cec9fca61a20e5990756d1f8da643689f23d022ad0d4489f434fab523e5193e47d5247c8f4ca3497a1e9290f5259689847a445267f1d838b311ec713f6717294ac33f8f8c795a965ad1)
(br 137
(k 8 17 0x4bd27192264b98e8c36acfc93929979394a46aa53272c2505326486493ac16a92794cbe924742328e9f51ec911d9c87d4752daeb540969f4eac90413aab4a5478754e83ac757341047d065a12796d068a999facc456ba5064e4552725307578c9504354c959cec4b465d7682525396aa1c50527a4ca65e21341272d51fa2b6a19cc763e474d51aaad096b243b91e35c7542c3146458b3379390a559942fd08ea3c77509160766f14a8b599745086f59a8c8095d2067208b56c1d613f450972284fb39b89acea0af3ace50143d067ec709dcbc2cca1304fa6196b3964856c9c488772ccc35088b60ce5aa1394bd42c32d6530d25e4be1212b92a74809064e9564cd750d9384e89d47c9c4ccbd6642596f925a2e45092d52b1c11b2d8faae8225ec72ad0d7c91f12246942752ac50a3e998e8436732f47e52d1)
(k 9 16 0xa12b430d4256c34f90a50f6a13a932d106d266061b4714958e868578e6612d529265f20d526e998198f5d4355a2523aa845352d92929534759ba949391a996892b40d0d12d52b45728f212a294114152d758e534994a436cc606265f28684b45b47a942451e9968b2c5286d344d5326760db250db410c72e682d13a8d14ae524a44e8f947a53250f939b2d32b3063a955a172c73448d21ad5142c90b92858e59941166a156a5668d34ea43446b44184369523e61268a35421d5732b01fb2b36b0d42c9141a4949598b5868b554ab6522b493accf911a95b45326b10d21e80be55e4c881c24c35c9292949143c4cc05a21a281d65062e44fcb96196a6ac344fe02f913257a7e24e92a3cb9a09f21772dac87ea1b392465ed1838d115ec709d1326aa460606d68a9429a458f2f65891404a7c9c524915291e4e69e1a2a0ae494a0d019fc1c68a4a1a325a7c3ca0949a68a16a8a11aaa909a838d1a4a94999c8990da7e8d13e40f64f4996a952212552b1c92b561e1a2a4a5a87a94d55ccbd6687017e9b1d8fa0e0c33bc7c32587078688d8999fa53077c8891860fb1d2f95e6b05fa0a4a49653076391d0a13a90923ac38fb1c41d1d61c357227c8091d264ef1f17286927419278091d0a99fa0e521f49110b0120d3307689011a25f11da789f32501b3c9c529aa3a9321aa3ad249953e7264cbc2026f21c3790ed19f82049d4ca53391324093a5cc74c9a7c1c106d5324494d17ec7676494d1949254241f6833f434ea2528340492a02d14cc7d66a3))))
(br 99
(br 100
(k 8 13 0x146c1146af1074bd2e5791e25a89cfd1f11f2f51b0c60cec578af47c839aa41d473f0519ae0e2350d47cbd87290a38fa26ab057d063e1aca4d060e49df60de9722c8f8981cd828f15e47917130fb57a8ee2146fb06f958957d8a0cfe268f9d89722c2bdf67b12f899f63ec28c8f30d060e6f94884c7c84c4d56ad14a2b52f1224b917131f645a8cea29494a772f0852465247d2f3aa8c87a7e8fa5e1f64e22c7d24afb9d8fb47d2f94a54529251f5222132d434809f52b053d90528c4951ea927694929292928bb3b97897a5c80a3e262147551ab44ec9790a47ca6824a662a5097ced29569316a884ced056092524a4bd27a0ab460c34929aa609f69246c80b5424f2f9d92d82b04da25a94d060e9537884c7c24ead2a6d54ac3d56b3)
(br 106
(k 9 14 0x26f1d1395094a96c4c9589520b015997f0f06b1f45343a560dea315a8b2ac8090d9c8fa2b4de8f8984986f47aa440526404f6af0de45847a54f6ad8384790f37aa42acdead12a54a0e1ecfa1ecc2af65898a4501202c1080c1cde30abc1f52643d014350ea10de41caac9cf6ad5fccc51a0e658a907d82a7460a556628c3089523e4ead5f8cb1073e542bf4991332c202f950afc4b5429ca0287acd0e19621d670f2b29ac7d564bc47a3e2b65f3b0792455a50ca4878738faac4de720dab387a1d4b250af488ab0874b94624f4743c6f20287a1d2ab36088f09587acc2ae1ecb5285fa5c2ce1e8f93b253275f9ec23e9194a9451a26ab56c240ea9d5995a47d3f205460ad8fa8d4a12a51952751525fa445fc3c9f8a3122958fa1e27e4b1313492948c9d7ead3d8182a3122ad5fc9c519295f8755984c52b2744d5b3f0eb0f378bf0a19c8bf48cfc2556624aa15fc3d0efb05190f3747843c3df625c8f09fd64eaa38fa0e41e5e12947ccc8fa5f394fe26c3)
(k 9 14 0x92aa43154660bec9798254b2c3463665927275821f64abf0c5286721433960862ce43aa0ac17d8969d5058389f092a5ac168a1c60a4afb25282c1c3050f1347882ce448a732f075416730743d664b44395e4fcdc1bcd19690521d3e24a7d07d60cb4eb2f20b0f65a943463e2727eabd1f8991f20b0f59868abc9f0d14fc9c25509183253460b0f65aac1f689a95fa29a55a958223b3f4bc9fbec25e3a469031f5191d11a7cabc928959298f9f6754a92989a951e12b475024bd4b2914625a8ecfe262943f65729979d60e07547a7423cea82a5447d46ab08d5188ea0a9383aa443a0a55b04534ab41482a5582475460fb4bceb4d09bce65f2909f8f91d8389f41d2b92c151ea568852bf48ea021c51649c1c1f68fc153a1d487a3b0552b044b5f697a3e8087547e3aa311d2550241ca14684060e1a5829d8290d4744762a6092f83a842271d608436b33983a74ea4a4474b3050c182856451979b69a257151029aa9339969134163a7552a3d72c3)))
(br 95
(k 9 13 0x9d4352e1c49943c4793a8dd1d0f2f11e17cea21f2f0b5424cf1b496764ec4e92d3249497a36990c2c132d0f370b0a3c38a75322929b94da7a3c4155b4de9a56e5a998d8b3cb4b51f4a4a8e518b0d1d354ca764a135a6a5a6d06da6a5a8116b0d11e4b90e9d60c9c26f0f26e479314ea7d320d14c9f347036a2ad1203034c88aa3c81c05f3379293526a68a64f910e3a8771524c50a9f8e94d1424e94ca37c8a90ce3bb45031013b92d0867d2753ef94ccde361d4284ee2849f438b94ba3425e0668a65fa4748ec34b3842953331532d4551620d1d9fb4425ca3a7ea996be60ec31024dc1ecef271023ba5d2212e93a058209599a455e22c44cee1dd8645c754220efb1bc7d9dc9ba0e8b5689192ead12625d863050ea1818187019b892c064ea3087b0d3a2049140532af0c39687b24c45a1d220871de4b1b49e02275310c39bcb61ea17c851d070f32747ab4939829528e83a4ea107d4a87d5088e9f4fb4ea042bc87a5a67a394b4fe0e1014c48e4b5494d4cf479392f1033f25b472b857d1c8995f0711d60a625952380c9cde9920249d2d1254264ebb4043f69f0f4a896a62bb2630f405324b496c9498a6a92c3d0150a1d66d5)
(br 131
(k 9 15 0xbb94a0a8d15e6289cabd669d0c124e43acd1e2cca1272828b34386f4cb455f2d1524c89faa437ace524ce1a1425696b0d17682be42b8de89a5e4a8954c90182aa44965e1f4998992f2544aa5e7344cf625e4aa0a4e4d228c9552c9c96a531320a18280c9d2a7337acd1e4141fc94cbe9225c9937acc96a0af90409226f519395265e1026f1f65a9432f948a9244b582c355ec909521e1a7c8649264ca550521d524a452cc443bec2ed0f2d12a47480dad32254b97d895a026f294a4b264b2759823ab99faa43988091d3ee926f9390eb3080ace4e10eb396be43244cd5a6f4a8569932997a0a43c352e43425637ca5524b5f22561b330de598b3285f325096b2df24b4a1405669957b54948a147d720a13a8d54150628e3a355933f54894a0ab91394fd0e0eb293265ea18686f21a96cfdf2264d513a7eca43f65282ae4544815c864a8d2f1392ecea409aa64a55430d1018d89d4352d50be48e895948752354240546454a4a6e5cce4a32548ec154ad14793f1030d25220672f90873567e1aa64cbe1a21d137ca849ca5a253592ee1a1ac6aa0cbb9f84bd1f4d2b32929a94b543ba66569515211e752268150851ca53a1d496be447c152a2572f28d4a1dc358ee950cf2f4cb455ec3)
(k 9 12 0x7ca3cfb2cc2ce365592b32d1fab8ab3b8fb438c9132c3061479f6c115a55b2e6e21c30c5a9ce6e99059b24f9479fa65aaece950877d9968d85a9868d32c9a9927cbee6f2f11b8f91e1a24e9013451f250c947892c9c5f24a875593ac123e4e69e438873bc6d6649c9d0c5344ee264d193aad97050a69dda2346128d89913ea321a8f08f28c8da64eed16190515aa90ee3f52f0d0ae28e5219d3224a97a651ba392f264fd4bacd9230c61aa425e9761c3492a12285014cacdaa0ab65be4478ee65966d51aa479f659a1c6a89527e6e2cd0f2f1aa0eed595899202d5598ab354315564adaa7765c161e0a592b444c8a595a1a22495a95a2cb25e559011f69f13ec52b62b72d52acd4627cbb3442052a294959692f3e92f4eacd32f9166132b3928b310d59ab47c9572516655e1acb89886beccb11e2b6524d496d2532b3978405464ca4ab321acb82b2447d2b27f1332d524ce1a44c95a26c57c875204479ec4a9bc2864a40612870c9b094215b45256029959b564eaf)))))
(br 124
(br 131
(br 91
(br 95
(k 7 10 0x43c41506a923641a6450a0a4ca4443c916891b32d520d71b1a2cb22d328d09150b54204614691651894a0d015488f252a6a04875088b11701116834cad426696808c312c2cc3c91c0452e06914589296a61a0a0fe4b4cc750f15259c06369d)
(br 101
(k 7 10 0x86acd131aa872344c4829f42060b0d53ad45d94f4bcaf358634a6261b4852d48d2363594e7d82aa4204919e86b4be5a0d68d2433d4b6524b4c746e0a25a912ed0ea527a43e3a206879533d1072d52843cc480a3a6b5a87321c6b4690f25c7f21e83244fa99)
(k 9 16 0x20621d054261e8b0e609d3184b4c9f6420c64c9f6264253f1211833dafc9cd65142161e93b54618a6d7e4f0d82cac30496276022359202ea731d3e98c4e53f8e9ae262727f53d3f073424fb0f9095f12264cfd460631dcfa47a1b39086ce6bf2b09d1ac9347864896489bc8089648a14fa12cc92461b3f82c6c57cfe9f81ad1b1b09921d1b210a2c8dab3d9885a90a46aa48da066d47853e46874161abb14e1cc9d35529908a71fe2656c53a1224a636492580d64399264382fa4c7f272a725c840ff1d31c4c3fa8e3614b29c948dc048327e20e5215f2530cc61ab410fa2bc7f6a93b2530cb543d6c3567a4749d318d52750e35653133d830ca35f1266aca45364a30d259492952d1b4cc7454c40cfcc7a593f0ff5f95a0c52cc73e87d9289ca7ea71133ec96361fd2f44c8d21612c90af9187f2bd3f9586321c99536370135894cad23099236362948d94c8494c4d76a11520baa75084c86b548a71330343cbb3d0a19294e46d331d11b20b2b53c350a12e318a743b0482913a7843a3e4aa910f1fcc628f0f1fe26a10918da64fa116a5929356573d12594853a460a4cc74a5a568d8833fcb54a44c32943251444ae829285d506026f085258a114636a705092e5648ca489a02305010fe9192848c6c9386f25cad4f0521e43c8f80922994eacc5095e4583f92caf9591d35894a34949331d8984064f5b23a4cd2c284a54a4998ea031b51893a1e86d6d4b11abb4388ea564348f5dc9c45976474bba5a572d080a8c86a9c8f5a87f234854c8a387d9fc74a3a932d52c6e0ad1)))
(br 97
(k 9 15 0x294c50fb41a26a119252a6c9fa462eebe5f04360a6acacfb2958a28c86ccd366f10552887aa487a95360a3afcfd0f50b1c4e8bb6a84e9aafb0878db246aaeec22ecc913b391023250f0d4d8c120d0a10f1b10ebb13a428a55d84350f1b64cfcbe10e4e60b1b09b919f64344e9ab2195842cac28d524e92b3114a4a8869f7054ece6375f13a608850d6869f6a9419254750d152609471b64cfcde27b131aa4e53b2118e6a9124e8869217d9bd2a632568983c9b49d90a64276724da566284cc60ce636214d1959be1b052a64d90d5d8d5215217da1e1ea72664e63613b130c94a8d73d21e9cc144050e2751d899461cc854e60a255931b0c94e64a3263687bed4e28c949292663b130c140667055a84cb051d10f9ea5a951392bf1d8da8c2649cca67a304a18ec4c10b3f4e63627a96b04d199c154a1326d13d2ea5443932b504f4ba9924a86a5a754a91d89a85768f064a02a921b399989991933099a85522433313b239cd6cf65dc9086ac252e54d1c4e86292aa96a9be56475290df2d0a190a0a51d2a73161628875092aa91325293a44da228d0529a8693a876289d13b1328c96a1a4ea1d4225a8f2850d4ace636013d3b399fc8490c3c14e87256731b095274df2b7d8a121a8911250a52a513262b54438734ca1a1751e6aa5576af04dc8e1e13645c8e5a4c52d8d8b51538da74459f68da84e628f213ec45c8d2e3ec26d024fcdf1b0f61f4ce4b5453ac8d5248c919318dc042663616a8f136999fc7606bf)
(k 9 14 0x17662997210c14d8c1314de20a90c6e1ea7064c16367d882ad5365da3c4797626d922028f14ed51c58aaf0e61432d928752664224b3f8dafc23a87a4e89acd1e1d4658cb82d4c3451e50967295786b32c7f56c65ccd8e23c4b95e4793a990d1136c147c1429c8f344a15a91d62ca48e9969488eb449b29ccb82b1d264b456ccb89ce4598cb60a44215164d9537dc3d0e3eccb081a2d7e65a44215825f9667dc3c5f95e29c4354ec132c81afd2214ec1212af9592b17efb13252952cb87a4daa4348f31c1f64a2be1a75161479aa3061a26d8f0520a2be1a1133aa0aaf296b3478a92cd8e7b2967d9133ec7dc0e6e14b3ed1f25a98a72a4af196496967dacdaa4cc5794e59bee1a8764cbc609760858dc3cbb19627a7d6092b32d8a12d2946c8eb2d666f538632cc3db44598a1345327305a9ad321ac26accf62433d4752d65a046292d68a755e20a4090586abc2ce5a15e4f54e5d2122a4bb539c45ab061a876484c89b20a4c9dc4cace8eaf0bb28eaf4c942bf0754056619680b14359364c93d82b054e1d5011228292d4cb2d5e1014cabc49d22a75f9bdab23)))
(br 135
(br 91
(k 8 16 0x57cacb314d95a9c122a59e88f2d69a4cb2c4191b11b529aa237093e8989bd3a6313a2349d1f6369907350aad4e0c64c9f44ad4e9d11b2ad4ea5598b52949965c848d8ab48c5592f86d6c436721de629092f9b931436b71b53853c6c5594f8dd6d668704855223d0d0e62d877429f6731b1aa2429cc6cfa48e1b5b0fa18639a3c7d6a868cf61b2b5391b0d18dd6c3f92753d4f2b598a4a9e11e12c933ed3e7297c6c57c8c979aa86cad970526e4f61a24e90cf44e94291a4e29ca1b5d05aa0ab9bc76361322659622cd50c71b539f423aa7b588b23acba3a3c29cba23b1b4c91b43956a1068c6e8eb30addae3b0d9c87b09d3f87b20a4ca2eb6b31524cb2c12e361fc27a9131a3d9641516a797c4ca99aa20a4ccbd4d13ad545899659310a15a93a732a636bf)
(br 106
(k 9 15 0x7db049b9f6c31053b92f9b9f6c525e2768dd3cfb3f8a7ced1b1064abee8e0fb43a9446df69526576b307f0673ed1d661dd76cb10e8992b28f136184bd1e27cab3bcac23d864395713628a3c6c4caed661327751d2f0ce2828d24495272993bc8d96af242978c32ae2613346d52877d855c4cfb628a113badaacadcbd66294829f6a9112488deab65b1c1cd3e0e693a7cc65756d4f4939d87d23497a369d0df3d09d4ed3e6195d4f4c65d9084f5965da64a08c64f5354cb0c90a7aa08a19c882ab898bb3041b58248cde4ec9d276c1046c3676bb4f82726f95d355304ea3e568dd7d866313e609765353d61a6421a6d64850a158623c38c3576ab4a8c55342ac65c8e035d43412737d36574114f18b2b4ec84468714e92b4bd2324cab246c34289caa72b4bc60c8cdf3d82831489aee775722649df68f09b96d8259864c4d16282c57dcbc4e8de1f69bd350a868c34be62908629867dcdc236aaa3c4e6b1b43a9c49cbb4c85da649d236a718e264fb0e6a79aa84538738d8aea84aea9c7340d1629caca8eada85f72f4385094f3b14e3ee8f1b0993ed4249c509cd4f2f498735ad2725b1b0738d8adc9c53ab6877dcbcaea4e3ecae4989ac9d4e254995dcec459274c89ec149953c8d3e0fb53a649d1167d9358da8586bf)
(br 101
(k 8 13 0x4cd5b63a942374713230636415932f53890ced0563a4c2fe9a2be5e10a4bd4ac12fca99d8852a4bb042a722fd5267a7d1c5fa422be5e9dcdc2f87d31491a65054d89bd343e90b1d18a8d9da9e364dca68adc15364f4632930591882a143460a5fa3460a5676a78688d2fc2734f8dc146095214ac12a60a0a7a6aa57f3b0c52a4a5308af2a4bf46cbd8e9f04aa7c8f4dcce2549c952af3b91b10b13105a69134163a14a855367a21438a561a0f31513e8546cec42886c16364748d9cc8d4e0de41479628688df1d4b54a1e4d146ced8eab)
(br 96
(k 9 14 0x15759aac23d0e4aeae3ee5f0d0a7acd0e484a7c14ef1b11eb595608f43a84c52569a11f3bab8a13ed218d88708730a6c24cbe4dbee5f370498af3b9b855caf3b48e1a4b4bb8dafc4793aab8fb23d3710e9d9787d21c938d847a369792b4360a9326e47a36126952365265e9c9f61a8764810e4aa3e9b3b13b9e9f72f12bab9373ee5e9d11e2f3052feae526461375b2732b1495364efb97c3418a50cdcda2d49ba0a858e84d6470514942a732f868872153b1b4f8fb04a90b5347a1b2b10247882a161a4acfb4ece4216a64153a5dd5c4092a3e9352ecda0f4a1226fb4153a21c4c90f1323a2734f24e1b0542c6d860f2b510e4ed274ae0a850a7c15138e882a268586882dad3b3911d5296a23c870de9ac0cbb3693a2468725686c1433c4d0b570b510e9d9c816739a7a570544d0b1b55a9c8297e13b210ab5991d4349d53c1423ca761957139c823d0e2ac89b0c9e9d0ab8989b2cc5598649a9e0a858d849c9b53a7c44d362daaaced0553a965ec7)
(k 9 14 0x8f26e9b26e040a6e6e9f53b1413e9d53acc7da6ebf16a324a539855ad495235764c49b935539cc53d3ebb2e853b0cab17e5592d64aa4869138ea5abb38895c152f0a92d66e7da1c3ed7e62853b14955d8bf548a10612a65f315aa7c5aaac3ecbf4dd6a4ad373ecbb4ab0e9a4dc30cab9b93b24cc32ad4e9508e93b47619571309f2acc353c14b98a6638a759837a9e0a2d44d98ec34be6e2acc38995351c5acbdf6879c847b0cbb2cc29f472ed6651df61655568e9b09b5acbe6e9f07f1cca9098a1c909ce6a9d628399526d275864748d2424866a6d5da9c96a6a4852d4c429e633554976bf4c85d966632ac30d36285f6435668709b29a86bed6a59cbc1dd6705176598a69238694d435768713b26286a1d6a1f68762cbc8697659c153e254bb16a59c15135587da1c4fe3b131a30561a9c4da267d8fb2956627d4e4151320aa7618a7a26a755b1d0b1b)))))
(k 9 14 0xb3256539672108f2cca795c14284a3acebe404a7237470dabb47c4c46c8da527b508d14ad1347864c4c556271b0a10ba9194845c4c7382cad4e4ac95a3a4751b5288b6a88f3551b3e9410b21fd23054ec4d6614a4c9742f8c939c14294b26483fa64d548c4c529aa11aa764a1d972f11e136999792f242929164dcdd820c129a994dcde3629d37658535331b6184f91b49e02a113ebb6a8cb44c9f19689c7480a3b27296406362a4b565cdd6ebf055d3e0a8997e2fc9f1213397ed51264f9868f0bf4f95613e9b29c8f61c6c4fb2c899a265ade6e1a289a3c43a2654a6c4fafc6487d6a96eb309129f1d5284d984549f53ecb19226ccb4fa9e5ec7166434994f8811270d0f6415268f64849d1c929aa03ed851e4ec9482aba96b5460d094169a96c6e8e9f10921e8e1276ac250d09ac152da3c6d3f2f5f927494cb24ac9023e7264c35525fb548a9219b84960a8f18a5fa8e4e17f1517e2a4a782c6e8e9f24a344a129e3614a29d0b1b09d908479d54ac123689b546493ea39bb0d8efb)))
(br 106
(br 131
(br 145
(k 8 14 0x4253686c7c405322644cace421224dccc4d9230986abc4c850a2c998afab612951162bd272ed66999088b25456c261abf12154822eb72114181a1a29f2926642cb5688ec850d5c84ad2a752130120253d9699598608c554c842458a10f46c85724f549415830d2028d90f65a56b3538a91960b2cb315532112e15b214692a415094a5230d14b2972ba084acae0225c9d254a726642b3578ad22c42522578915395b0d40c4e92a24f49137034cacd7e6f0a19092a485010958fcad7232505485524844ad0d8fa557640c26e064a50d40d16a15f8a14250f2a45d90f2ed532121e21ea925d925dc354e28462942a92565da555ec30970a925e5a84a4f4959845afe062848b23687a4ea714e50b0c2b57f09868a09f4c329654a9c819760d6a754a342ccea07d59c255a5da5c5f94f82a2e42b7)
(k 9 16 0x2a5030bfaa87162839afd432121a050a36af54c8447c0e8e10d5092e23d4b032422567e14a958f9212855ea99589914eb9254a912a5395ea55d90331c4cd3f40d0e28626a9047cda869c54e1cc8521a9750a5592c30a12cc599430343845c0d7e0a927437ab4a1afc0e262cca120c4693a06b46b0d432b2ec25e125394f45ab642b708b90a06284b321a25ca159c9c50a521164bab4b90cb4e92eb32868203d4e9435f1432953c849ba9e23ca107f5093ab32a6be1172194c4c32e065991340d16bf5b8c74344b976314b92be9b13a1aceaa154c845c895a5d421e4c74d86b27f134789b5fc0d871d15e9097154429d8b21548a725c2ed2b2115143c4ac853353c3410ac13254ec727e8693f499924cc2546986cfc436566f90aa586042ae656b304ad0ab959893d2d2b86a9c638a5c84a3a3e53cad669d14eb89270438bf3f53c6ea24348d2cccb11f95a96a790aa56f0521a25ab340c4dc868e40c81afcb30a759bee1e2bd032a444d034d90365895152a77dacd922bc958ad2fc4758a5f97256a5d17211f61167da857215560c3c45a444ab254e26d4b4ad5e22d5b0d25611653c3453c8453cacfb6289b4ac86bed7224e87c35212429765aa412ea9629825c86b26c56bed7f0314e4950d3249292153c74d6494c914f1d4d8a52a59625282a9ca9152af95b1d2615e3254ec7172529528b21a4cd21548c981a6c43e06fb2129089b25c50aa28f12eb981887d4426ca72e4a18ea1b2154cad8629211aad908ad42456a9e1b4b2524860a8789d2a4ea2a50348881ca55a8b14b96a4e63a1a2b6424244e9fc8710e8b81b2c127032a497318a0974e64244bc84d6a694121b0940c29c6b46917219485c94f2182cad6f2f))
(br 135
(br 130
(k 8 14 0x176af2a45bafc47d529292ba08a9908852ee02a70a95b97e40d0d659eca8a82959962a4cb5b91f27225602256832b2a30d53a2427cb72724aa9e0215e2756ecb1324eafc4692a8493937a9e43230bb4f9720871dd769f5f8536826d1868fa542549da0a3a27672c71274ec84998bb49e7690891224950559bed611e69498775ba16730d53b042bcf65589191ba39dca084e9927d1961f52a80a667256e5e92c9d3e29f534ed2f24a81a4347438ad9528712aab638cb2429924212e5e8710148532305124ac9cc6ccb40a7c3686d4358226642ab538a7045a054eb91164854ea924214e813ea756eb3)
(br 151
(k 9 15 0x31e760c15ba2e2631c9995a3c4c5864c50e86a42486764fd0d31c8b898871bc43a7645c844ed3e458c14a89f3045b22d0f0d13ec7ad923187311313058739262a90af9c95227cb648c9ecc4e651282509834d18a6098e0dac714ac510ac14f854a1a855bcec485523052a9995a9c18f31368a714e4b2dc932b69f6084fd0e9504ccc6e6ada7cc78d9352630d28290a635d2467309f9a898a844fb061a8540d16bf24e399862242fa958a608c15f8215823049961a5461836d469a2fc1b4994fb0e633527e13236b0e62a911215236b0e624c53960c354efb095242a953890a9a2768b0be36aa662a71524ed4ac74995b24e4854f230214daa731e76099319f47d9b64e276a72fcc431ca7318af1e69a2632b48676a54f8a0a432320690a9486a43315bb2c20465a654e56cfb2b72714224e5d289324245094a40a1676a74f88f276275967f29a1fe768b24249eb695a261045d9da9d6e15b84c6c53a7618f3b54eb68b0bfa389f28ea13f8a0aa298cd50d53bed0eb3)
(k 9 13 0x9f1414facc2b69f2dd6605d50cd4adb1c30c9f408b34c95b49c6d4e4c55b16e4f98f3b65c844349c93542acd4e2442850a8b638a731d86276a113a5694e6d18e284cb23e0690a945594e156c750b0490865d06be2743fa8490a9c90a828b9dacd6f1305729cc79d91b14114e81a69214cd4c639274dcc73e9214c89a8db3110a40922c153ced3e1836b5342748b29cda14f0d40d82274a159ced6e27c8b40d86bf1213b890a65660decb1dd2a254abcac1f50926501908674aacc2ce020fa59d045dcc52a4e4a0a12a7d5e42cb4f8b311a4e916cb15a5090d5590d658a109e37a74529528b59c4d6e13580b2c55916b72a50d16e4f837a750227d1a4591b32c8122c8d3189ca2c8d5588d93d33212569aa1a46e7a46c48b2c4e5966f3191b2621666f90b2d322852b2cc50c850d55a554e0bb4c84aab4a18689524e5da65667b0a79d860933575da36ad879274484fa9965a7c3989f3d9036590d4850345add7f23)))
(k 9 13 0x9491f13105849053e87d47b2c27e428994782acc4165622e26117492e445c952b0fe14a56d05171359884a82b348d4d65cbc598de4bd23928ad849864bc41a4a4bd1d61a844a62697ab408989aacde294a12764ab32e87d4252530c61ae60b1f06d32d4a2dd5a2dd2f598a0895d056eb311e29596505672f378cb47d0514d52843a6d8244d2521d672f3e8a526e8fab459c1426ccb5294d568c92b5672f84847cbc23cd61d4ab60c7c414c18f892a524ac35c7e9aa597a6d86c7176305261275db053b4f845cdc167298dc7d6e25d8613e56adc4352147d5a30e3a970a122d5a26d1f4facc22d6e23e9b4f87d22c998eb065e093aed32b31163ba4ead1965da3e9f2024dd1f50b0c65ade46bf232848bb2cc93b04546373f828a926a82a7d8627c40cb39d90d12a92d1d3f270c186a8e568972364d6323061b5523249c60c6e921b446502284a34d212999ad1d3f2f5f886cfcb32fc52846b254e25c3ca9542c3093a05660a79faa48f89dc7d2753b053e3043054f3f61c158efb)))
(br 130
(br 131
(br 97
(k 8 12 0x23c4b52e2754ec114e578a9c3c4bae51f01062a5cbf4e8c55c81f72d4bae43ed2e9d4ac84474c98d8b73ed3a3248f95e992de0206fa9a7ebf236a29cc46ae43ed2e3ece24c8b95ba7642a9014f398d8b52a66751388b517e9d12e5d8b79cae49c976951769c9465b8a71a45b9d4e2a990853a149d0bb5395364a55830d013e72184851c61a9354830983395284e61e71404359f649aa48692a10d959f66f4eb0430a4260a9443438ce52ac95387d8b24ad044b52a2751d43672c103896f2b4b8715482dd1b0d9cc844e53b015cb1c998af11ea59692346ca0a8b2b3992b10d53c3d0a4cc91a668b3ec4c94e242c74a54a24d1f4b56f2b4b87d23463a1e16e49c6cc780cb44865e2374f9fc744fe3a878b795c3552086ccd3f2ea46a71524a891a5532af02161b3f5488fd153f4cadd76d1)
(k 9 15 0xa908121d664ccb521e1b231494a47dd45523ec3d90f5325b295984dccc1b55e59bec5994e126815ad844ab061a0da86a9c2bd253e9667b63cbc296522fce64e89d5c90102f8633ec6d4e5cc752f08e8fa46a454e29d7246c5391e35a36032b0a7468a794853c746594e8d8d973215484753a5cd2c5ac60d3e3b1b2d643d9621ecb9188ea0491a5839891a7c76374908ed3d9623a9d2e6962949d29e4cc7637211274fed692a5e14e5293ab9a0cad661232522c4e9527d047a9437a5e3da764a2432f45ae425e7d4e94acb638489f4b909d40895dad221830f244c997891116b9242a946a9c8d8419928119271538469c4b5a0596b586847e574d11e4ace65a92b52cb486854ad447d2287a965a7b052cb5228792195cbc1bd32126815a847a3eb91274869647e56c71225251f1b52c742e63e4364e2e4c7436420fa31cd72d89886cb4489774591809f45549dcc74fe361bc5f11e73159a58c7a0a9a5d1164794e5d9264f1324a54a6b95a35a2b7))
(br 135
(br 91
(k 9 14 0x18e4e5531334446d4a4ea9c206c14e92134636bf13a21253a05412b72108e53b454acb040a032b256236b7212fc56ca590b2c27c9929596d18d8cb639f46898e31c4e4a9a7cfe36182c78984f64ecb28e9f8a3c752f31d8313818404d18da2453a945c9a2c195a3c48e4a31e9a2a49ecac9eb449dc86371f1862a285293235357e27491ad596545211222b67190c8c49d1fa880fa6f9cd6e4289539234fda2048ced4f5113a2744ed5bb79268553ce5830d18e29309152a727e40692990e6d18d8a7095d054e5d14f1d5c85c9224e582a73461a46ca725e991226894e3d921344a797aa4fa1ec9dc749088b216824742a485adcbda2b911f3d8459a33b8ea5ec72a2849229091d25e3d95251ce73d68c6d4a50495d3c9da264754e4769f490fa45b1c4c8812449f53c6c525218d91d27c3e9eebe91c9429e4256ea22b76fa0cbd3ab3)
(k 9 14 0xb31662cd4ec125659895a9c5a94eb360a3c4f96609f9eacd0e246a92cc65836cd49ecad1e23d829f53c6c5399625e4993eb560c345392f598b312aa760b1c53868a9d6625652967534784fa6c8f23ea7acc5c98a68966771668731c52891598bb3141b49d39acd324344f91d3392280acd0aa78d88f1394964e4956756d0eb307119d0142a6c24a9d599394db1ca7a568f9356288093f35047d4e5741368428da62a7e7a31c9f46d3a34451c89ced3947c0d218e93924e1aa76086298268a7c8687f4f8afa39dc869414756613a42acc4e90ac14f8d140cc529a9289f47636b3a384053a9f10b1d202c543646a7182628955984a9bc52886a1582a734676c765aac21c2032b14ad147a9c3454ac7928d12a48721a80a42246990a547a1a8568a9c29cd142b1e3614a23ea54d84e51ea51339ca7572c71a22acc723cda11e9f31cd14288d9768f4a92b25442b1c47c0d3a54424d8e4e92b3986a9d82c3))
(k 9 15 0x13ec12461934d48e4a28ebb324a9923928be9f173a393d2a34d496a66760aac2ed1e325321a236d5ca52543991e4ad3a9f12ac960b0c8dafc5291f2cc539a247a96366586f27ca3c7c5989553b244793625485538a54bc4fcd63ec360b1c23c47ae51321a2351d4790d4fa9c44e8e4ac9fc749f53accaf9414768e0fb474fb2c65afe4e1fc9311f13116274a69828f2367d2530d95a9c306e689afc0a534636639f48f4369a1927d484d191b2c1a2b90a9379a2cb0fa478d137c4e8e122204d152cf468ae4fe4ec730be3993e33cf48d997270ceb953ace5e42454b0c264ee0f65da3b252e51ed1256236558e74d236c1a385db0e460c71b16e5ea7091c74c992a5e12ca0d3656495561a27b27e36b32fe3eb70b34793d1b5820f6548cb4f8a759cbd5e14a1254e52aa760a7d8e25c4b8c9494545214fc6c6492a23c9d4fb054f1f0529fc5298264a9e363246494b1b13e25a9f52992c18fb1d86fb)))
(br 100
(k 9 15 0xab44c86a532f129658949571f89adc30cb78f847e4a9b24ab315a4ed82a797a26c72363061a14f1b5984c53e63a6c4ca7605b26c8b60c344c55a60b1eb6a70a78d8a72de1a63acc86b2e5e1322770343556a711e2654959a0686adc22cad21556c789c3c4341ad4f031421f4a153b1c54d6681a1a15325639ee5e494ad2267d15286a9c46d5286a5e51d34568a992850aa454ab54e0be98aa56b290d69591b4ac97d4d6644e06995b851c6c89a5f2b434509361372f53c0c52851a5e81468a9226a511a52a8d3644c10b2935cbd42c761c1c4a8ce2665e0875988765cbd6e26c2653e4396eb309b4ad825ba9c4392a89913658fd304ad0954fb2d4e254cb8189b2cc5ba9ea6ab1960a4cf69e872dca759c6c65884b2d3e3050e2b4ab8878d816eb68797b04234ad3c92a25556cb5388744d6f0d8791d4a49290e53d6f1b16e9ba532b2521cc6b4bd4e196815b8571cc94a042cca740bf50f031424be66849332d5095788d28c94a54af14611f38ca4bb4aa5d860a12a51a4b9aca35b857ccc43cd24c65e2a51aa71821374d98a52b50f63597643d36c32669690f98859d365f0943c360f23)
(k 9 15 0x132a714f130fd2654e5bafc2dc5c94a8f0eac195a26c704cbf4c109f559768f4bd4e1372f1ec44d4a8f04d91e515295628435a3ceac16383aa525dc4cbf5bc7c819a24dc11eab819a2a7608d18d89b132a797829e998da9e4223623681608c1319562a49f91ad14ca9c528a12068f3a932b722a23c8b26d4a1d5823f4c155b1e262dc7b26ca69a2262854f898a147b265531b5fc3c4d9725b97e09badcea40a85311461bd7f1b13f2be2697cac528bf4688d0b7468b73aa8672284c50fa9b1425c9365f9d4e217e9b4cc85520972be56468eb211424d88d5395e15e479d5461d42167e815fc6e1a4bcbf4843d97645c4c4a62611aa72dcaf266432b0a314ebb468a32fd320bf51a349317e8f2c85f93953a348f37c6da24a47515f60824cea4084993653d7d1b398dc848a8c1176432f14fa0a6e4a65f1363840a6c2e5028f12b26d02a714221abb539ac29e56142c729cd61295ca5ca731c294a1639ad372f172284b95b8b92849b63887a654f2114215f4dae52e6382053699538a50755c94251c6b529645c94218d4a202a0ae4a13a932286526d0f6459363586b53a051f1312624e3624d23172549d442a040a99199e36994dafe0707))))))
(br 125
(br 97
(br 99
(br 139
(k 9 17 0x41cc1152f912a4b859a54a1479d45391e14e7114eb908f5da860e7ea3460827d43073061610f85a85f223d1546c42d1f0f1424a91e4baed6209719c5c96223d432d5d85dcb51595c1d1a5d1f222a7c9756224af94a41254b4a64952d319756246a3e36047a56528d047cb52eb17e85389720d2a47ac58212a539428f44c5994e2cca147b35ab470ea5889f14e5091e6d10ab3146898d8b90cd46a841c4d1468bb10a4e8ba8358a5c23d62b37e90f46cb30cd8788f44d064fa85ab3525a6a850c672fa3e8329dfa17c4a9fe362c4a11628a889982a72c5fa83478d541c60c551b08fa599afd9583ec94839832d26afd053aa48d83983214f8b11f31b29ac11254b5622ce6afd14e66b561e8113e29c7f8d9152c72d0fe0fe952c51b1b0735886350c951e11ad125abb519152564f84fa548f4ae2a5348f87c2c96a9b1960887d2d136a88f1596090f58ae43389f4092b60962a714b44e8211f4b94a85faa51073543fb052a2c4858fe95478cd19a8f08f6689aa526781b544194647b04234cd5362b070854391f1b282a88d6479069293f5466a08720d0a2951eb1083a34852fa8e52fd508cd28cc13544a51a27e8d8ac1c9aa1a6691520f291473146c6c4f83eac458a951e4a4b1aa32b46bf54ec9)
(br 130
(k 8 12 0xbb47c9495a16c112b85b545190e4f89f3249c88f64d7cfe29a2859b3908f66b244695242aca304a92b29aa16a29f538a129423d426d5dc6c2964214a8f928528a5429fc57ca59c8a8a3d922a2854fa9e363248da9c25aa942df2a16a92110b1b3249b24a27e5b0b60cdc528f92953e4fd922074d13f2d608c12a4a127c50974c96a95f2ec3688f66b241b66a9f8dc7c9fa565da3e08f5dcfc37a925293faccae161773f0854fa944ac53cfcdea925613e519acb5946a79f89f8f9768d9089faed1f23e1bd2a4350aa914e2a53e0a5afa9e722bf3f5da363707)
(k 9 14 0x44d4e44d669d0c93894e59aa489a94176a5308bb21a53b24e29505194f1b9f847a37474d4c92963e1bca53260ea102965a454a557ce5466a82c51e579d49f32582272a312d3a992c12565d92b84b544e6ba2966a53656fd8f852d043aa9a94c544acb1a6b04649624d4b14392ba68b14e4588a551b2652fd1664e5424b4873288f33656d59f858d34a6895559354389aa5c58cc4e211acd338a5a1c5651a564ea52a542e94d51ce6b147bf4192754a962c10a19cd564391e12b3f24b4b59b561e0b19f93f95a832d26e95847ac67f1526e9592b8f8a0cb458c567f4d12b57a3e324bb2c425592a39fca60f0b115143298589695f1542e6e0a585cb49aa763e2bc9f22a89cfc57d425d93e64c7c51d3a40d423254758a3e4a0895d94f3f1364f89d1f6bf1f0a2528539c43c976649fd6228e9d50a3c4fa1e284b11625855b50cd61a23c9d29ca3a6d9a29c53a869a858d91b1434314d4350a51d3a2435f2ad4a9b07596c2d8244d1b23c9f0793363689cfc9694a609394e89caa59b1f13a54906335922a50b87acc8f8a3336363361ea721640e3e89853cfd1f27e3623e85a1d1387a85aa2846489d9099a9b09d90921668a12946f94aa4948cd3ac2e0ef9)))
(br 135
(br 124
(k 8 13 0x9509729c994aa6c9bc2c9ba5a23ca75890d23d2b4d1374aa4242c1d52a58d1d174bd0ca1825e8f2d45e1a27c4b52a66ce44a96a4f95e53d366ecb1564ca9a4853e4343acb42665abfa382166b77272284b19a8bb2665b474382fd4da8cc454cb62e335210a1428a14a94789a4266ce4a8858d469b310958685fd34da4350a285214e84cc859b3553c6c45d2a50d1b4390b0792766b1f0a1438a92cd9a4d4389534729aa1c2d2b2d263174b90b10e8b9fcab2649d26a26b1f14338cb52ea15f828637391533109d8f89d336564c4a1274cd8dcd54ed50975897610e5f8874e8a76699ca68a6cb68e9725a66896d1e1abb4d82fce22fd32254876acb424c33a9e435354895cf410e42932a7a9c858b07)
(br 139
(k 9 15 0x14d22afd22a4852d9790b9294b1668aa15fa214369374ad042350b3110a297154b68281a6a6498ab2085aea7c5c9b44b95e59a09a230453b2c32d1b599091914f3114e2e4a7608a12cca77e88113a5ca7caf29d97411fb593c854a1653a644b90b57b2c85a32c1282fd4aa94929822bd964944aa4ca5205fa1832f182658a49fc3aa548147c9453c6c5064a2949796bf6b23049715e8d9829309747a942568ca9ce63f52e46c4994a8f3facc8a87f53847c555e3052e81a6ac411efd46e5621b1997847ac43f439a3d675112a4541fd6685334fd40d04254fe3e9fac19288523ccb1562ed1e1fe1ac111a1fc36a36a229d531b98b2429cab27444966528b93699a166b14ea3e4a2965dd4429e6290a642a4a13696648459d453e1665886d46d454e858d815cb6484ce9f2bca894da594752e36a7169a18712069a9765846cce858812c4fe09d409635153acc545725461a97295fb350c12069a25c42d2e53a866a4941cd4e4b91942a040fe952a64ac913e53897a9d1229c3394ea159850bf52f4bcd6a21646d232295fa4b4fe9509d14e2c9fe4a96a041b54e2052e2553d528398cea724a7f59cd6825455d1662154e8717613b354b88da154e9526a28e8553b342ba9d42afe62d5)
(k 8 11 0x4c99c8f09e18ab32a4ea435352a5329721a13e975c9074c55212ec52a56687073838ce438810ea9f18ab310ea94ba4c5069a2ccce2a4a0a624facd0e305514b9fc4b98a20632505514c4fe49519132b2cc552534409526709998a9a73959415454d0a94f84e8da9f43933319a8428e71b46453442d663626613312628cb061aa713268859e873528ea1b452b558d121c9fa5606543956fd9aa5d722a460b4429a991a2cb29ac14a8c15365e9f9b82785c93e7e95aa4494ce46531102508cb98cd41ce5f2b4bacdab0b)))
(br 131
(br 93
(k 9 15 0x81c8c8289b2345a94ac518b479484dbe48aa5295858592c62f3f12a6883f62e9534572255ab1f0a94352a354c929490b1486aa5f21f254d7d21828a92362e1214694b291b48ba0a6aa5427e9eca5926aa0aa904cb363646daaf98fa9c8b93d4b4957ca0a05392aa15293164c5c4d98a96be4236bf058d91748c42646c925a9f84da5636f904f8da7f058684862ea528260c15724353d1832d0a79ec5c3c98a5389b3f52b230c18dc15aa9f0f9858f99186892a992362e08d50aa422e735092324ce295132d19485498b053e4234ee12afd14e5092aa912a8d39c5e3613f948b195c2c9684aa665317162608539cc6b4cc8e1aaf036ca42c44ab2662948a3ca60627c958a8b196a34588a13346892ab1a38b1ac992fd8b896a2e326562c52d9fa544a6b24b496cfd62d18581432b3451b1b10d45cd14689512a46b46173f8284a99b1b1630b0da4b4669631b268cd388609426d92a6df28f)
(k 9 14 0x25a9cc2c949f212f53c860a51e2e4a45652958cac948831d5631585deca391f0a931653477ca0a102a925290b162e0ea419944a9634117e0ea952a56266c56176307c9527585846d0490a822e62aa53e445d41ad95b1724ea4e428fc142a65a2e63e264758ac2d3e3e51712a7e9532922e17e53a0453aa49594c3592a318a234276422763ec52a60a45466840a8e2ac98b8c95ac95a72256b196852ce4c994dec1a3299c9298aa8e162460ea6f9484eca58af910d4858a13a6f54a3f0523e6698a2655290864aa44fb162a45559504295632924a2a652c97ec5c47df228b23869154b62e22aa0cb45192a2a593299f866847b4562609594ac348299b4595c2ec6af20a2527cafcea1f28f0f95092a5988729d52bf648152c927c5c17ea927be4234c514e499a2a927c153e11f1a293828a97ca7c1433948e1a2629c9392a67f0d27ecd7c8932fc8f27ea78bb2546121538c95fca43251e3246491a42d64529aa29d933d10b214fc5c10a54a569f499392cd2112664921139a99399fd44dea953c1422e90a0a934f84ec14648decd538cd1254b68ea95fbe4ce27b0d256153250fd4087324d532964c5c9497e20487509924a42850f3962be44698a1bcc90e258a4c4f9931f54c155f1b252478a38b946d04a0a42a54f854a5c50a8aa88a52e4a194884cbc4aca52f2b11f28323848a992a7daa23e971d45a9aa9f0d51f5824f54a21d5f2fd3a6699c3549d4f86f0d59ea7cbf33aa44852e5f9214fb15f219c7328c6acbc6092f398cd3393f51a9ca0a5e19ca39fafd9303))
(br 139
(br 79
(k 9 13 0xa32428ab0445546fd08f50a2a2e64211e9294b2d287216088d294891c451a0ab96a92514b2d0c14ad8dfabb05ca8e4a4bc5dc8485c558219d2f2dead840dc63ea32edaa2a5151aa27a2a2fd2fa0a5c52a2a524954968231592a37ecfc1e5513044e982545924f68f61659356aa5e54d3f0fac913547d8e4a48d2f0a11f4a564c94142972cea3357ec0ca68afa34a998a4224a9eb26a228e8d31453a2a05f3cc569aa514f0524a2a66218a53a764228cbf8abe41b6622a48d27ac5278c5234fd53b26c22ed1509e8aa4aa893d09e2362b7d53662c91822a662d524660a57050fe4552162be4b23447ea0446cc44c51a7e850a34fdaca9425681a8a62d514e95c1418b594169a1429528d0586be43f64a8a8a923662c9428ada0456cbed10bb5386d2782854f3f9ecc42a4bbadc84648c90852ed4f3f3685d90aa7449032568559d466b1b)
(k 9 14 0x66a3c2050a9acbc7ea0c305fa19aa330428e7efd32c94aa29f9832f8185b1cc548da6093c549026709e33846aa495205473f09551a3c608c1226a218a9929440a36c29a895234fd589fe36c91aa7e8d59f96352cc11f24c9927e9aa60c7c6acfd463f47e982954784ca1c8d2624d6424c5213064a19289306a2215f27f23e36bb1962a4265522c62a7f8d9154fc9f8e6264d53f9965453f51c0c4987ca4d461fa469524f398f91b4b3132a91fab1132510be369668aa14ff1b64afc4c88cd2ca1c558222ab1335fa0c15985d13a4c9e5a24a8f9295627f26aa71f26087c964a2938d87ca3ca189347b0414a95a191efd12a3b838b449a9f260a551e2528d2944694b3553c6d760fe54c94a887f094dbd4e8aa34c5408c5598b0a65531b043a856610e46a8552166cd0a13162a19d522cd9b3f11e335666591525e9edbd4f1b40bf592af))
(k 8 13 0x304a31664a9a2fd1f23f67e2ccf98da1c42d827ea5c10b9f8eef99c88f2a59227268a8d1b4fcdc5d8fd30606253035193f4244ae520fe9f9ac6daa4ad210c14f8c164c0c284c14a95227a485519fd6490a9442933354f8952a46d152cd64c6e0a23c35592a328e142c52e8996684ad352126b054f84aa0a6d1529ab35931b7ca9c7ca5e3f459b567e142b31152a4fef98d885a750d10d4cbf48fb543552ea3051a5daa48cd597c0c829f248cf9a3c6d3e3f47ca8d031357cc6c434a914ea39f87f0a159952670734093f5493ea78d9230ce3fa1c28c7319e46a781cbd92bf)))))
(br 99
(br 106
(br 133
(k 9 13 0x2ac838569ee7e9b0ad9f862a2e1e8710f2fd164fc3dafd36254a38de9119a334bf0f5593f14d3e531295570f43ccc0ca48cfd362c44e67ead458a90ad7ca44b12957629499a4ef9272c155c4c8b90593815337cb5631741d1e0c14a9ec2c4cd9aaac4a90e4241ece29287b2952b2d55d4e3e10e66aa40df314a99a2450ead11e3d996b119a5898a335422867717d2a334b165aae1e7310e3f62e0ca489be4e2772d0f914964b04de17c3f554ad182c93dc9d7e204648ea5f0bb32922870be0fd2fb2539328ad3151314a9516b5361a9c97d226f15a4a8955f862a5291324be7b9f8324a53e6769a90460b14409927b0a5568a562a1c609251f31318252a55221f25d122a556894cfd92578fa8c94a5614b5d9952b9692b2572d83864ca495cc498aa2a2c242e89521d134487b2ec3dd1d2b39cb48992a518f619ccd44d564b50f398f90732c0fe9528cae28d0e193250f264a54f71f10e52cde8f08f28cde438568c164a54f6bf938949bc50a1c254ea3250525a989d4de162bb14339439952b13a43882ce4c9a49391fac92f92b162ad4e44164ec94a9ee7e4b53107b98a725f26a566624b4609b69a0f675142ab10250a1e72950cd2c676cb18240c961eb3)
(br 139
(k 9 17 0x5dcb425d5a5dca41229794ac48795a2fccd5d817c732ea5c1fd5a5d906b358cd42325fa9e1e810a31fc89a3d5a1fca32c576262adac61ea50c123e5f51847a8c8b5682f982a35f841a84a323e8f5988f26e4fc44d466a2c652fd0c147947271471b53b245292e5385895356a1e2c5fa7344d1614e14b2da99cc47c0c7c92d52c4d76207051f23f67f1312d83982b1419254d4314a98297e66cb466c3c46e0b2b226a514a54893c14bf26a98b35422a439a4e7f4ab249aa1e4a5314d636464839fc4191ea9969291772d17641cd5fa46c3254e8f93ac5662a52d14f271f25049152ab47e927c18f9358235f260c9d4ec91275881966ab1428a74b88d22693a45f253d4abb519bc658a9418509fcc52a5664952d4a4938fe40c83359bc5051240d2e2ff4159cd449eb63f9038fa9412ebf6590341893a074159d1d5a17e8b28c7e91b098a4acda8c9c9abf4ca1fd272b6fda0acd922fc58a0c92a5a98a822a51ba3ace1e131278b1146822064b2066f48ab441a6223df224512a9112a316226296a6ab1328ad146b125682b308da5acb1fe9e8792d8fa9576870913065a2bb310fd52cd52d11b989472965b75588bb1766326a4d577031fa41d7673064a44817c92e60a8d7e49c2ed232d25a8110681d1c93b260a9f2064a5fa167318d8cb12e54ace5a0c52a4bb96d3d1f5182ee5a8da0625491939bc7e87f93b246096747252968a1c3d1b98dd57e19d4328c8d9b443e8651a5c93848cc592f926222d6246c9a9fa671fd42b36692546c5d8b3548c162cb4a083face8f278287c935aec0d2d28ab0a82a3a5a60c9e26ab)
(k 8 12 0xb3478b35fc9c15256993199988f28e273f09cbe6263e4fd2c484ab506414fd212735993541432612f951c7c418a9315670f0e643d068191b49c93a1e735f90d15b0f40c39a06bf0bf4364e24b273163ea39d91f084c7d06819468123e8ca4ec92328d89fab264c7cf626d8226d2546e0f53136658b15d8e6464b1c7d062c4bb81d1e0a9f2261930d29e15a7b2cebeb144c649224366259afe4e28458942ad09550bf47e8732ee5a8d91b9ad6c9a91ba986d16250a56074d2128d8a3212737ecc63e3041fca764c9c60ad6535931f09b489624cd034b8a15989d25a93dc447d8a4964f5d2329cc3583478290d19b1b44c5f8488912ee6a64afc2b6122461acdafc9cb59318d8bf335139a89aa829cc4d4a2fc2fe0689ab446d22cd64c7c2ece2509358984694247d23355f84e91b310de9166c3df2ab)))
(br 100
(br 133
(k 8 12 0x23c8b1fa56aac2ae1e838c119b0799a6c142fd0dead4593f4d85fab445bf557130cd7e982282a8a7e0e3f4c120a66c1d3627c8ac5c4ac3c3052a66a6c50c954f89c879296869587aad5a7312a0ea82a558223ccd1272b95ead9294b06f4acfca49495452b2783852a24878cd1ee7e8b21e8fa7e9b16237a3dfab31299fa2e49d1723e8bb364a3048aa52af27694cfd1f153279c893a732915f1524a8a88aa4a6f9d85794a2ead2764ee4e8b85fa344692a6f1274692a7b94c344fe628289f9be768bb360e41c929719ca6b1f2825484291b415fc9c9a8bfa4844cd525a0c5c2bd1a2345095a6f838bf27ead3d885598b152ca5faa3)
(k 9 16 0xb1162a323e5f99a519274648c9b50d60aac1f451a964a2547d1b44da963625424f4d8c9b4a6a730d6087d4e50d83a7c47d4649c43d173913f8aa0649e13255691b2668dab422a8356ac449e86bf24a8dc148398243d152fc49d1541ac55a1c42c64e8fab5473b4f8136858db3450e2a21c7f8d821e37352264e59a9b8f913286712269b878cd2fc5f8bf51883a1cee4ead55be45d95e418b1598b33e441a7cfa2cc59ac59a0bf5d94f271424890e55902224c62cd62cd5185f83699aa15d86d2fccd55a142c4cd3182554f589fccd42acc29e4e8685393159ac49b88921662f96685f2fc31a9d1aa38d818d9a46a8c19b51928bf28c4195151a3653030c608f31b35521cc8327e8d95ea346c560e0a34f8832ac8f0c6a3a0a248a95650493ac546a5061a092711e7f58acc93be42b873335562ac3f95e83938559fe064c457d062b43129a89414fcaf8ac1c318630fe53c0d5660c58a631529d4656c589fd671b568b31564f851cc4ae0b12555b153fd0c4a91e1628f31905143ae856a3c95a6ac482a7d0644d055590d14ead51c9c2555a1625faac9f30657a185195c40d7e82a7c20ca393ac69b1960817d1aa32822bd510bf418394ab11254d6a21b45597e82cd13f306831310e454609cd626688f898c122689558a8a2447b0441c8935d05462a2a0a24a0c54a8a830730506ad0ada34b15062a11aa383982bf0b147a0e2ae06182b1418304c68f898b122c892b49d90d2f9128d51a9c948a7a845790e89146452de83887204895195e8214f190a6aa28f8ccec2f90f2929e39cd493a9e8388317d4618d1f4158acdfb17))
(br 124
(br 85
(k 9 14 0x2349d334908b35899b5f20a668a75d93f172422cca726d9a4d6270f26a0e22369abf938c513ed19b89f2ee2e17e9d928d114ac542c4f95f2709697d1a4e8cd2748d6888d2844ea958b1f9ca8c9c9174de362428da7c92a362c5214f97f2720693a6640ec62268599d2d9c8bf54e371f226a1866a6d138dc3e6a2173717ea0c9c44d0b4b64e2168733433c4e1f3926e44d379a80f3514e59b5f93c6cde53c50d1b49ca1c5e42899fc50a5a2444e4cea125b419289aa5b538dc7c05790d0d1b89c3d4aad10a5052d4cd3946d1756887a6f0b3144e95a20c82a145fa46d727378629b4a0a5a829414b61e44d059ca7502227390a3416729d1372d09b3c8fe5190f1fe26ad52b043355262844a0666c851baf825d5a44ccd489bc872128da435f3f8a52728d2455e46d214ed0b4f840d1b37ab62e14a53a6735266a90cd90b141ce864ecae5382fac4cd99a34598a6b3666a1c2e1ecb)
(br 79
(k 9 15 0x8bc9490a4ec12768bc1c19656942b10c187a4ebfa3858b2cbb2e91b196b11825095a4d91765c854a08b50ab456c842b4bb50ac483a4a6088756afca625a93a4307242c110b45cba484b152ab4e74324a6595b494cb5691b41cc12b4cb58a422851b12585c1c4db04cb82ccc22b33568a1ab4cb0c12b45455aa9838ada1c5e4212711715a1ab4c122acb14356a0e2a515659833b20e204286428a976871758854c1ccb20e65892d1d833382a0c14253a142360a9b8d9178389b609254d4bf2d652a2f215691b2429285691b5198c5d970306290356c8462c566e2960e182c518292afc4250d183152ea6a52ab64e27460b4427582c507d2e94aad8f937079296769bc9492a5b1f18a0f271568755f8a6b160b27859274552511b2d18b210fa6092d4851556846c858b590cb496de2a4c549eb625a92d8e16315766f1a28111a65846c858a4fc8ad0c9088b23d834156a962ea3)
(k 9 14 0x20693a86ad32c60883236a19fd5a1cd1e658a718283a5c87a3c2ee864552d46d645352d6088f92a3623d97472e88d92d60997471970f408b324a8f083a691aad32c4794665a050e15b1b15b071460e6ad839294c45d9294c6075165a342ee3683891252a8a628d4b596a914628c8f274a3ab64a17656acc53a8e372737c5c2fd225da0e21eb36088f97ea1a1c92873839bd5a11a4791751d232d4cd0f65c2c2763e92823d4248c4c4d8b33fc9487d0d5a658a343c2b8dead20e4950732d622b4c132e261bd467515a23f1315e8fa8cae1473932c51c1cdf2924a1430714259ce4cb37c1414e1e0af89a849391317e7e8fa8e720a15695b51c7e4a272af65a1e16236b325acb20e658b328ccb929254b5829143c11a969bd96bb226518899468d14689c2c32e42c53788f1fc62c6c47d0ccb4392713f50642c52423f91f4331ab62ea5)))
(k 9 15 0x4fc52a6b0f0a543ccc3992722a849595365a4ed1ca693a0ba4e9bc654ac3d6613343d16a511f43ce67b2cd5a2ec9f2ba9aab5472509d5583c91e379cc89aac2953e37a8d5a274ad21e56d64398a3c9d3f43e934d59b0427eb3438730f65d5588727c8f8d12545048d4aa3e1e7315a8f8ad9fa8c4ee3e4ae7e13a4a9ee1eb3ba8608f67328d5efd13e5798223c9f13eaf8a81cd82529672d0e61ce5a57c562e23ca390e89afcaf282a68a551a7e4e2e2a69ecaf05f46aac2ad4da3a76b387b2c294ea29522254acc355a0b951a4452d3f49d6639ab4de12599a5b6349cb39151f4b1cb46892afd2b6824552d4ceb27314a1d517a092527f150fa568973acb6b2a34fc1c26747658a546ccb0a547982106c111e41b2e8e14665cd4a55d98c9591b106c115241b2e8e28ca546c9694acb5d9be2e2cca3086d1d66c10df072665db2e16294214a352c6c3e896a071749d4acb1964a8cb4e94ac112790a5a49c9d2172d40893d052114985cb54b074f850a9495a728b8a1244b1a3acc8f92e52a8c528af20c28e169f93a2e25a8d8a5274a6a34be3fd3cbf27e8ecb1364e48da7d8a22652ce61618a3150b52d34a6885aca7e3e47c6f2fc40a7c4094b0b93885d05190a740ab29f24e8dcae2e1331255fc9cdb5d17f0d2164da949389f92817d3e3fc9d9649e369d119a6a3627e72c5a3b055705))))
(br 95
(br 106
(br 139
(k 9 15 0x22cab03f98b074b839a3e4e8dacc4b8284a7668e71b40d16254810a7939bd461164f1fc28d2b2740d569118a7e91647d46147279ce360b3a394e731354ba8e4e2c66b47e069f2b62ce8e8599a518b328c59d2d2e1f27328cb3262a8b363625c7c8ab369cca315124b47a0ace4e4a448e527f12394a329ac7e06ad1822849f29c4293ea39f891a2cb328c51ca7278ab3f9ce3618c5594221d2ab30b32ae8e2acfe246369f31b3054e730de09537acc4abe4c13f8f910237b054ea3938279ac41e4a1b50712ab3949fc51c7e06c922651843a64b5a0eb15985992c264b159a1d139f85992c3f9cec613258acc2665ac11294d460a0e59cb4ff637e827e464b12a4d53e182957e891254fe3e483d4437cc51a7309536966878d9230c9a8c94a8a7e1c541246c689859b250f29116368992c56653c8b4bcd60627c1d5514fa5c4391b5392355931504a1a07514f9b4184539c51a4a9232826f4c8591461c53e29cda6f48be427d2a4c89527d1b2a227e4a8f58acc3b864a46259dc539cd3e27b2312ac93189914681a44dec193aec27d761dc4c50a5da2d560f94c4fe53a2c6090e4b6a6bb3189aaee0618c6d1169725a98be4e6204990fea11028ca635b0c685897a36873fa544093e4cc95670f)
(br 124
(k 9 14 0x25c89a9d1629d473f19a1949139849b344393e7353c6c64c0c2557628c43aee1612e27e7ea30878589fa8e46bb84839967478d89725e8781c7c22c4ba4e7e4b49316652d270b48d760284e729a3a4c27ce627ccd2ed37238d891927291932581c1c59a5e2d71f1565450f1b9a93550d0b988ab13e5590e24c39a7c872ae134313e50d0e5584395671a8cd41969721d2659c2e5b0f0a70ee48846922bb91a8c10564a8cbb85accde276c90839fd2a4caccf603fa04a09852a28e569927f50acd0e0ad3f8e6c92a2142569fc7328d9218b5d0a739d461f2f21e5995a51899245770b14e25cbb9f8971ccbb3b86289da4a367f25c1fd2a4caed6747498288671fc733894259d0348913a0ab50f2821c51a1b532246714a9822470348aec4787f508a106d5d9c52a2066d48b255619c91a3e48d4e73039b04814e92eb30b63992e93125359262563ea30714a91a0e6415274720b2348aed3f27)
(k 9 16 0x12f3327e4b899a5c97c8e4f0928e48e4f1b12639a622da5ca4d2f0f11b1165dc1d26127649769323e92a364ee4e9f8288b25c508ad43c8da4ec94a9fc2b48db2443c3cfe2b46291d164ba4c5192712b194ba7e5e2332503d9fe4e7e8a3d0632959192d4a4466da5f0bb96a33132469685dac4a19494d25c878ca629585885a273f1195465f1b2620cd98a55258487b0da26546c912abb85843a84c9162bb89c9c1fd0e265261564c92f3f50e951332585c3e6a08ca5d3e64cfc3999b1b01628796c2d235d92948e370722685a3651d234f92310f0b5d8a6ac44f9272f13e1fd2a4cc8c7ec2d9327a4acc3f8499473f093458e71b3b8b3065245173f4393318298c6c24c63459473f538ad1264893e56cfc4895a2453f334b8b324c8b117331519fa6622d3f4ce16bb03789527a2c85a5e672313651ea215149aee5a0ff494c6471b8384994e3054691142538c151b242ad222c483cc551568212b1305267f2623d8859bd3b60a8d9242d235da545584b8c960a4e5e0553da8e160e6ab0f65687b64a8cbb919dc254a13f92e26295568a30336930721d2a7f649051332309532c2d76b31264c4a73982ab0531518974c45192e5393e460aa1b439a15831982a7e4e4d55953460c64598a749cc61f0d04f8c164cee4e1660fec955c9c64886ab4c949c1e522b49f26c930195413fa4e4e1cc8b0956495a7f43acc19239a4e4ec10918695a87a5c0953facd924953e09194c342d727398c93fc952707978971465d9410a1264fec912abb2455628c5197250484a45966b2ed3f2715a49cafc25414fc1e4703)))
(br 100
(br 139
(k 9 17 0x25250d0719b25b1aec58e4a4950752e52af0c10ad304c68b24e8621abb839431f2a0c950d0bf2951cfc4d5293f82ce526f246ab57892b048389159982a311e86a528ba588391eb321a47a2c5785f948a13061aa39fbf4494fd11a6327d461cc51c345183fab6a2ab2a8ab15ab3196bb0be7c8fd599cc4a86321a9f5990d7ca8cf224c6d0ab24a934790d49546f9132519134951eb31262b4fd32e52559455e1b4813e456a7c518ad478951f27d3f44fab4e7450fe3987f56aac19653a4cfa0a3a49fc39a7d2b0d60c9c3e4c1a18073a495e8f5998325a9829e62ad292fd098a2d26cb127a494d58e62c186c3c8383ea4d82658a332c196f92cea273a2898c5449d76c1182a30a7a8b2d560cb1569928cb1a68a34695a1566d146b37e9e45195a6588717c737ea2e53031353695323449d3e4693c39946a74550223437a6a7ea2a42a7c2153e5122a82a6a6d093978c53f53eb34882153f27126fd6091509393cf50d235622a427cdb2707ea7d673503ea049515a9f608571cc39ac49f59c96a21cc569fa6f1fa931021c52a3f56657021d0a9159cbc22c9336a0e8d1fa548ab24cbe24e0e2a4fd59ac65224ca6ac45d87353a7c54cb14a8874bc56ac51629a6d0e67d22aad4f9c4819662544ad46a62cc49a55627f10e0e66f14e87a99621f4ad4faa41cc49a2c4fa8cbe20629aec4fa2c4f9cc5094e9336a366249c52449d364f150fa50d5b2515a3340fe6f48d34ada8cc5f31b)
(k 9 16 0x40c19d671b30460886a2c932cc86a8e7e27ca90cd33acc668a39f982a78d8b3306072f1094fc9fc34f621b4706d4289f519332f232206c2a8c956627c8da55030e6a2c35832724e1539ea7e362bd1b49e1b070a39fa361771b9393346c0735da7e372712f28d0224ea38dcfd521fb3f2322a4cd83c6c4bc9ec6d2a3f4264a13d90e4f9314ac6e6a305070ab3aa7a1ed9b1ba4c9d6607346d0f2f05dc6ccb438539834d3f49aa8aa4c6d572723649cfd94c1e0614699a06771331473f3da9c45a362be661fe068716228c599964a9fc51a9cf6182a314e732ed3e29c992b457b2d0f270afcc6361ec879995526284d343d9834993c1e1b2321e1faab9389f9dc3f4af9187ea8e7f2741d521570f21f2f05f94bf45251e94949928ab293297ec9c252fda4c1d6627e579dc598b3579494c5461e4af659fa25f4960c9c9f84c996bb28e6227e60aec4a93b60a8c2f8eaafa4c1e1b0b11540e4a8d8459473f0cba2c0ca6a0a2b50e0c549d348699b0507356a1d4f1b9792f07110e53ab66b1b8784fa4c4aacc2a4af3ec945352a29a958688da44a6a559a217454351b5351aa308729aa3a4e364c61a126a324a7f55ab41cd0d4994520b3d28a2cca324e9a18e930d4a82ac93a6c5455c955ac193884a4e49e4a8f06094f3d14f4d04ecc69560d264f0d12398c6e0ef9))
(br 124
(br 79
(k 9 13 0xc141c29c9d91a1a21aad286c123e2e42c9383a2c8b8a983915274bea322e48c8f2470d83aec29c9d9092f8f94315a469254e892cfd1f6125e4951e51997458b89da469d242928afcf49d91d160f0309322c73979560cba38bb2a53b83cb5170a92d84ba4d1639cbe1b0f0bb1768f9289292549a7453c34a1aad5a11e39a4cbb8388f08148d566721a4ea5c47aec254de49a460a740aac53c36c609d92d8492d1453c368e73608ab1229d11a5694341d3a7118a2656a4e8b52821c5229d60d2424e1aa1a5e1270d83a54568a0923634ec95472725e50e0e2ec454a94597723176b322a5da4c9a85719cea2cd0e14ec1829ce8e4548189121c735d92d8aa348ab145388d5d873a3aa62e24c5b19c24e2e524a791a5e31493a39cc1a363a486f2044b692a2c8d35ada3e0c1b8c5d26a316a6289ac0c7324cda28e2447358a565a314a72561a11e5d22a711229946aee4f1b)
(k 9 15 0x21b071173f1322758327136458c123ce622c733d8478f67343c6c869238d822c7346d2b070e7254786523c5265a9388b83c344991b1b275321ed0b1178d93a9360843a0e8bc6d0365a442cc938688698c869ec9087d9692d4e92786a4d8225e9345d9621a872a65452786a4e0e24c23527178dc3c928933c99621a874c892a1c4564a24e5b171960e224cfe399760f290738b90f1b031c9d17609960e71742c93c8e0f0d4a8498874cc5c0cb4925646479231cce30712383a2ecb46aec24d3a11eb322e8389d93a4cfe41d1620e4ba4e7b107459bc898ae4ea4d2224e8da060af1b599fc81a2c32d078691e16649c5d238daec4ea1a974392743c49d0f3dcbc83a4f2311529cba49cdf17043d0d1b10e53cbe1e9388dd0d272362e2354349e0e9339ab415abb92a3628cc12862864f2867f81ab42b64a3158229f2d071a8cc411ab149a47438daee2e22f1b28c3f8dec129a668710de998ba4a60aec9aa4a58c39dac81cd451a3693a6923a1ab64e4d493927a1b048bb2c2a3318bc6e1eab))
(k 9 14 0x8b20ebb043c8c4fcf73345c8a88aa1a9f99c1d16254ad21a5ca7d2e14d4fc9d1717286c1d7653133458af25c54a2d174888ba2d5a45d771309d93856a5c3b93f270fe57899a6294c551649c4cd17295dc1e1a41d2710d4a60ebb6888b24e9f1134ba4ead2523065a21c92abe2a93aec60c3e2e930c13f5074895a304fd10ead13643c1d161fa9105f4ea7c86ab52e4bc21d1efd14947aa7258787e86583c347e94745d279294b4fd2783a3d76b31660ceb38d8bb34503608c11435053d60c0c2ccc123522305764fc6e2e28d0d06d468f64f8339469f65c8c4893e2664ab31a22ccd140c51e831748899215762821cd4e48a745d8a739a153ec19390725c608a98392f33166659832707b41d5248c2a30d3daccfe1530739c6c4596681881a4eb392845a647b08543ace3624e8dacc1cc938dc5c93842c6e92216a30d83849e2e81a7496a4e256330d60a4453a2e12a9b2a60e10d8d9ecb341c90a1ac19384294f3f27f172424861a26ca3aa6362a67f074584c90ab324ec181897a1ac112d49d214e92786c1d2e9f08ba4e8f59859c9c4c839a4e8559c5e3649d964348d89345e1a956090d4cd1b11a23cfa0fa32cfd3349e1a9321a4351b4b6924b442d26432383aed6305))))
(br 139
(k 9 13 0xa094e8d89d3054781a7c2ee4e578af878182a0a8e4e2ccc124ea581a7c48ca557aee0ab104be36a75688f5d84b5234694b46d4abb5788a976628ab5485699c43aec5dabd1b1b1762b5524158a2ed1b034f893286ab1561cd62a72bc819564b63618a9350e1a9f87be48181be36ad11b37aed4e246a7cb4428a3548875dc6cb797646535a39254d6a30309d544b34b95151e061224094b715189ad4448d22a0cf5055dc9d3e206ab2320f2c5599bc40cae2948d9353ca5576106a52cd629f14a0df3113a814a99a1cc8b58a9e1ed5023dfabb0e64389f031463f4e64dd5f1262f8e76f478629524f97c6c5886a962b3a884ad0451ac58240cb31271b3065f27097acd033c9194d460c9c544e6459833b4a88b206599cd630f53824d0a54935414a7cf57628c4f19cbe13c9145492a6a50d35988a32cea2bb43c6c6291a7e87ea2d6f135a790f514082634fa893c2f90e675594126a22c4f97d45ab0311624d03176b33c8913048daed2a4ec5f58c3c2c5228a90d988a32ec559ab311762ad22b3a888110a914bcb105f9ecc49ea0b518d847aec52a8d83274f84a697151512044fa458a14b3d27cb17e87ca2a94d4d1a4bd0511ab154c6c204b3439560572ee7a979634912351157414fc9c5890d59c3d5ec9)
(k 9 14 0x274b94353f23077918314be344eb234faac869a24d49aa8d3e598869dc3e94a435069f58c2c4a4249028727cab91a1620a9f10591a16a99a92f0549ecee21d660fb490ae5f4fc8c97c2e1ac908d87d27642a909d90c9d3e1a286c9cbb24e8a8bb96915a98a6c9ca4aa2aacce1aaf85825eaf93ca491c6c1257ea053f0324649e5e2ed0346c1e4c19e860d261682c9d3e14d0f654d264f23133a49054be730b57c35922ed1b0c93f92f4fc9c9792315b2f4b87eccd1b0b19ea0a97c9d3f0d0910dead9793d24eb121a92cbd3f036a87f04f1fd5a64843b26072f129629294b6162670b0f637c8daa9714a648c99185890e4a52d2c4c937cce16af0c525aa999846c860612e5798b338693340daa3142c45340cb3438cf478da7df30714e4b845a9c97868972cc4b97c99c9c588b398c3441ea3034f83bac4355660bb16d4a59ac53f350a52cceed185883abc97152a7226868254cd4ccb5aa8d86aa5e5e11353a2c1628b53c34d59da4c0e6ad2cdab0b12d588b1277214084a87d17d632d12d25d2a25a7f58cec54cbe1a26ab115f2f8d8950be9dcbdaa9f10b2be6e0e73b53826ea1cb59b0b4baadf30f)))))
(br 101
(br 131
(br 100
(br 134
(k 9 14 0x28c51cbc51a7c24693a6749488bb98afc3e54e4a481a6629e4f4958894c0c4a57f3325327b082d6475f16a5354f272662664f0b989e42ccb54b8a5c5cc35185197717489291875922e618bb99d25621662de46b530c5197717152153295f93f33b092313351977170bb4f879132bb5fc2e632d0a48959ca62a73991751811ab139ade1e20ab708798c8c3e50e414b15bad4fe07d21e461e53387aec438878b986a30b3afa1e2c53d4c6467f4f81fc792ed624ed330e71748d248b977315fc6c5d96e2ed2a45d2f5a9610b33f946950fe25d6eb54084a9463557f3b13d8b86aafe762fcb3296b797d852217e0fa915b9cc48d3ebb25e4fa8c9492d7c94b4a54d919fd6252c0ff5348adc5191b28ce655c91d2d2f5f05f8bf438915b93f4d91c9e630912a2c48498695212ad0f94152ab5af882a1c8295a9f938a4c5dfa4bc45cc34aa7c1475398917a4afe16c10da0ee3e53f3345d1a5a92f548a5c5c4264e7ec8ca49059cc2c8ba163f52d29709919172475b296b68ca53929264f72f99d850225e85a527cccc9194b97c244ccde8493d2e32db0841ade971748896c5c5493e94ccd0916e3d91731909217334d8a4ccd3e7d136b512999894aa5863f4b0ab32d8ba356225e4fc9c8bbf4a4c2d82af)
(br 124
(k 8 14 0x14d57ccc5b8fe5fc0c4cd2e18c73578c387925819094cd03aa90f4cc5462f0342e62226415870f40d0962cdc0633f94642ce62dc81a1c7f27cbfaacc454ca398c955a2a4b7103392a62cca3146c3af95f11a54c8d58adc61a2ebf39cc69a17e930bf4154e92a7c0ff5f92889214931267f82adc4990228d1242b0c3796e26ea34f95e2357f178e91742c619761f5529f1862ee2ebf1525696a46922b796c6c2a4bb4f9254f55e2de0616682cf5318784f90e5fcc6360b73e92b4d0e2ad848a92623594b59a5c1666f30ea2af10b45ca616f4130aee5ad5)
(k 9 14 0x7f2be3b27123969fa1fc97abe4f29057d62b73f89f2a43fade0a14eb7918af85c6c859fa1769f13e4cabc4a4de91a9e361fcaf21691d3c85a5f2513e4bd5e9924697a9e4ed50fe48d1d4155e0b154abc54b166e13354abe52166b7186af24a9f1862cd6e4fc163643cb710525a84c8d3ebb07ea7c7eaccf243e5a4be129712358a5e82899599512c552af6acac1bcbf948489524b44b91afd40ca41cc5998a9713db0aa258aa65ad5578af2a28489f2fe5ad55d85998a25a815fa8c1672d16e96c25aa971094085498a25ca959cb5aaafa58548a96aa5c4ba1640861a8c971cd52bf0a90a6bb6aa7c3f43ea35020fd37a5a949f5522a48162abe661467e8fd1315193139d7d526f0b339adc2544aaa4e60c354cc546bf14f4de2a2055215a5896685186a93392357c628bf7eabe875da7c548631cc9f0c639aa4fa2058a1472d4154b1533d59abe371724a4c412e3fade1281a69397e87ec9417f5198cdc98c6e2e1fc673046194f5108d214812c53e5fc6e3a28d172dc438b15b9fc9b8a8a12810fea95b88bd45094bcbc3e9172dcc34692a2dc2148d33b0d52bf94897c9c1fd5ab70bb1fc5dadcfa56c942a65e2a56e5fca458a5280a822045f87f25ca9979bcc3a8c75ab03)))
(br 106
(br 95
(k 8 11 0xbb91d9c91cc497986274ad5ba2c4166619a5dd7c999772791a7c4a8b7266fd4590b19afd578409fa85ccd2e21c9f44c7ec8d771715312782ccd3e2ecfd8b83dcce161fa4ed2f9393385ac526c72ce988a7488af24685aed3224c57e4296a341cc8b8dadc31e5b0b56be455435aaa9f978bb3f62e61861a6d2713a5893e4abf646129504fa9d25d6f09d3e9fd6f0309f309022464396ea748893a16bb216af4c90909f8ba3b511364cd3f212a2949332be2e22f5184a457225e49e465bc8425c8b28a5a22c859851b3108bd451a24e4e45cc78591b43d0322d6e915684c53b8d88b3f646a712d7ec5c2dd279d8a5bf44fc9e470915e1bd165d83793f2345dfa2ecc785ccd630d)
(k 9 15 0xa91fc8b2ec979760bb94c85033fadc0cecd8da4e1328bc86061ac9511798b342653693c85769f1f22561a3f527a08f9808cd2a52790abc25e4fc261a8b8c32cd0d4745998717958af1bcc32a5290ad90cbc9795e15e6f549fa2948110e579bd8b1799866abc45d232f8585bc9c314fd84cac5b9094f58a4a41f4b34ad05017ec5c2b53d62a120bbafcc65af90f215e830794c9029f2ec5da522ecb784a46c24245dcb6630d21294909488fda092f0f2359673d80c0c2b65207156ca415af9258be27d86996282ed3e99938a715a599769909f9386f4dc242fc5c3db0ebf2191a5c5988bc2d2b28e41d2d5e42c4eadc40acca8aa44589f254deb16384cd0486906b15d861abc9f11730ea280a345396613ea9a884761a42d663353f490938e8b34fd4562266026f8d854a5cc710d85a523168245c832eea218a813e4c780abc4059a5da1aa89515488ba1a972ed8a9f9989f2832b4364e2ec1fca98d9bc2a526c712f9998630e469724e6387f1526f8d976b712e48cce2349192e9d808a92dd064ccb748d76af18e5da4e0a724d868d155549be36152468f31b2ec468f32791838963515647918a1bd53552ee669f90c1430e424044acc456d2b4127a3f4b7a0c0c2dc8d25e630d212234635389ea5d8612ec32832706f30d2ec54cc8646334a92634b12a54d441bc8b12ec3a8c0c98c34398c649a82564235875524e62d05332197830d1a27cc3628af4b49d5bd0427e6661c34498a0cad6e4ad8691c860a4ec539234ed3e4c5215695e8d037987519689eace4225c8d1bcc398aa44152e57853cbc6392f3b499414f52113348d2e46c153e1e448e7a9761b1490a264c53d5359a334c615e39a3453986a982addf30f))
(br 124
(br 95
(k 8 15 0x87276a9a4c3447322caf31e961273b1a32345d7645c8781a348d91b43e9611a9348d7681a6c40c8da066f8b8bb91aa46388724e370b276878bb42454a470f86828c9396a1f3b6389da342044eda28d51b34276a297c9b91aa6361559ba04c781a7c132cd8d93748e0609f66c6e1648d2d43c9bc0c8689b27cfa0fb4745c6d52c31064895a4361e19a244fa46d141f4cd4895b2905a95b09aaa63378187f048cde461fe8e4c6a68b15245d534888ba448d25353569ce36b7)
(br 135
(k 8 12 0x9719a469523ea7c4b8a89f53154b0c40e9a345414253230d138290318c84a5a9918654627053ea62b708d4f884a4d0344d6e44d213350561b1451d261e4af618b31367909990a0a2ed9a8d4f8264fa7f29a4592324ceeb51398992622e468d5bc6c499315253d9195e46c18b099e91b3b2126893d62c8c9d8972358b334f854abc2a4c591a5d864bc68c144699a30e0b1b25a98a96a4a7b235bc3429d1a2668d529052c46291a58ced2640c5498a1a3053351b3b4f8634156ec7)
(k 9 14 0x66a1a9988e8ce6f1fe3681ac4c5103b797646d033fadc5b98a688bb316ae2ec67538c5408a91a2bb86a7c1dd0d85853d4137c2cb745d02af1865b91d628ad3142a59ac3206b72be522cc81a12b742c15f2166a3ac540885a7c2658a5bc261a216af2cc919178593b42e670d26685b1c26c3aa526f54b0c54a1657c9b2a50b9493b22f0b63a941ad32949766383461b23a5ade5a9717691a6e2bcbb9489727ca3a56619a2af13268aee1a2c43e966a50975291b0b6384f96e61abc2bd032331e4225cc74bc3152e2c58e6f10e3788d12a830fa8699a6f85837aa41526f31e5b0b27ac5528629bd0d61abc8590b15e4bb166e25c579bd2312e5455e818688baa4c542d8e9f9987f186af21a2470d5d861a6d9a9f16e246b73f9234dc58a1cb75788114ec74fa3480854accce216a56390d2a52330c2cd393aa030b57857a945907321539528cd1f48d54c056e1a27f2bc9194659a0419ab113b51aa4fa4ed4ec74f9be370511b40e3a236819768d52896a3a6f2be4da1654ca462899a06c537b0d2e18444d233faec54c8b3787344c933fc6c42426cb256a2e5e12f2921c62a64ff035b84362e8d26c335070b0519064bce659cb616a51026684059a8196a3621c812661a1029762b0c9192390841a0440c369644cc3256738dadd5eb5)))
(br 97
(k 8 13 0x33a9c2a4cd4594151931506069f101335faaf2664b48d2dc95a024fb14a08af94bf646972025b85b88162cac46c055eb51418188b152970eaafa3848d3340d1b4180afc5192943495a2e4a61ab5579290994dd5e94cac8a8b0abc9f96c5c25eaf94c352e2bc4fc348dc5d7f0b0a38d89f29e06579034b881a5c4a64286a36af5a85191691d5c8a9214350a204ada3439d4c33a7c1f6b68b54c6ca9a5e91c0d7e22c45cdc29e1b2317e598bf8689911b5f90c6ca3858d1e1b0387c7427e2e90891dbc346af0b09d91c855e4851726c8b894abda30b06f4b97e2c41f6426f5793ea906f27e42c503a9bd5e30491c84d14fc366629c0cf5f59a1a22d6e6f216918a721b0b37abc2469daa94a68921334f22e4de9f1a24f89f2a64f916d1aa89f86afe3646c99b448dc845498a57e372b2569195199c361f05)
(k 9 14 0xd124e31c86a651796a5c54840b361a234a52bda2b50b55049f4b9a28dafc4355e1a27f46cbb09d68899ca61aaf5a8bb23620c94ccd175792d4cd235dc34127273f88357849ccd1b2e44f9270d5db443d8a694d3e4ed271292c74d5c4fa9124f1d07d9daed26c75fac41fe4e11709554ace366f33837acca4aa30d878254fb0b4841327d85b442a4474df0b3ec5c267518b84a494aa275999be1603797733a4c2e470d579332672315e24d771707f22c499cc91926bb4685da4c81126733eb4445d2324e36554a89d66648c39a4e4e48c938791742d3348c8590f9da4e99a4d770d5f9274ac526670f14a11b436a28d4acdf1709528cdf0b08da5a93d7e562972d0de5fc6c5fc9e3a0fb5f11a4ecfabf5d90d2a32f87a4d8e46c49490ccd9a9b1762fc8699a6f8d831ea30d2ec31d0d37b36670b10f2fd3a0fa6f43d2d0fb336385dcce1a2751b10624a6f3eb1c10a6f8d82fa16670da88a53344188131cde7d1069d90aa486893689534ae822464ca764254ca32e43f92390a7468c34c74184350a4ea4d235fc9d3e4752b2831743441b4420e2e13e419f5a220cd186abc8b84c9cda23461abb0bb68897d8e1620268d7e5629e971774b89b1c2bec72eec657883296af21abb91c84514ca12e4f9772d2be8213eaf13e9d9092d2744ea7c85abe5629c95976b515e4eea2d186c9c9095568891c853a4843792145acc2965ad15c91308b275272b6395114b90cac90c8ca588da8b461b0f091cb5a2203238b923908d112618e472113e5d8bb49c5c1cc93afcacfa2474f08b5f8931cd1ad1aa917045c8d1b216291717ed1176909a323868a52649f59c6d6f05)))))
(br 135
(br 106
(k 8 13 0x30c4caac9a95af92465d8ce2321e67ac31214c8af431232b91d4850533d3e8e29497986f99b8829e497890d3e467d16691a664e29b1926a14b699ec0455e7aaec84a789d22e874126e938c53e4b3a789ea6b4f18b374cd87518ba7c1ec599be1609ad3cde8f8b866a2445cf2a507d90be53e50491079448b34a9226f55b1c7c941338b35dc479cc1ecb33e53e529f6a24e882c4d16234a8aa4a527586b725e82a8220ac58b82063b0b14b173e899984599bc2de0a909f4ce26b010ab4687ec8cff4109eb162e3ed448295651d234c93d0c537d462f213c890a8323282b70bf8092717e42994e92f18a29f017ec8c37c5cb74585b8957ea334114a5c87523317408a69f33d2e4e35107ccf45c8c51fd67353c97f010fa274793f8599e495a3c858697)
(br 124
(k 7 10 0xab94f354f5310a76291f33266859338bd0c18b3d50e42918a7998a8c5e636f2429ca9a15da1c856e0fb395358620b510c64c95d3260a8b136aea7e5e27d5113661b06164851508b544e72f08f3062a1e461d46634d8bcdc82a160f28d8b846c5c47c2d6222f692c63c9826107d45e869b90533517a7a353e2b482b45175b9310c5999bc6691ad129d56c7)
(k 9 16 0x274e7172654d25e1329ba18999bafc4cb3460860a048b9234c5329d22eb924eab4f8a52a2b916a4ca756e49c7345c1ec733088d3e87337d3468aad8eb124a19c97558975c8a525c92aac990a5a8d344bb066e0b39a8a509998cd54e790a798a344c54e4f93d0c53c92a8d4b93d4cca6cc4529624692e3c9833547aac16325478b711e8da0860a3e6ab912e5389f29cac8c19aa3e4a14a3ca5c9f18a60a9c294b1a89828fa6cde2e45c9727a27d1aa711a5b83055713242979752e455235fae44cc32a27474b889963475b8b11549d3054f0d8eb0c8aa6260ae24ca9a30c4c54e5452e738b89712e4fa54b107998982bf24a26aad24f4d98c8c2fd5a7ec2c53962305315fc75564c4a686398a2c618975a8c33eb04458b13c89f29cbf608a6c9e632386b241c6a22dda22e49d5547d3144e9729f08b5ca6e4e9373e93962adc6898a4e4fac70b116ed15c88f282a89f53963da54a2ac8ba7c1f642b72a32f14e19a45ae49d5b90b2acb763c9486ce5664e48687d63847b3442d8e7d59846b1d4ab10a5338b71865ba16a59b885a949396e85ac58f410b33167aa198e2dc99b0e1a2dcc92c462a943698ac39bd469a16268a42ab15630d2e2c53e4e56eb90a758829e932f90c364631c4f98e9d2a30d21ac926645c6725cc7a388ba8f2726c4fb154e19c8ea5c68b1e16ab22e9b89b26f0b4b831a3c9d4349b53b0d8305)))
(br 139
(br 95
(k 8 13 0x8f50d310a9275866a8a97c9ac7c893cf5373ea62a726a29e8f9888f9bc2c4b843b1d620735ba9d0b7c93342daaad11961a2a1724eb0c5bb552e4a51b0e22356256d45f201ce668582aac1ce0a85ac5831d08d48c4c89ad5d1b3113123d1a4ea5d861ac8f4c5f21ac4c95af90b747a5dab0118e48c8db04f9589353e4a7acf236aaec21d2a4593710e61ca52e116fd11a54c54f91aa97358f90bb4f88727d2a56b04355762445f85a5e8623a9ba16f915a53b042dd0b84a3a2dca994a5cfa0a93e82fa8c974695c2b4a9998ad539cc3686d4a843ccca756aae62c9)
(k 9 15 0x18b2325cb580b0ca0862c04ad9a91946e3a48df26a91d82aac4c6366a862cd53155b246a8d523b0555b1c2ac8d315f217d376a992064c4e529b84bc4d37a8a3747226bb5b848d375493762be43166e3166a46662c9062967196a91d82b1e9e6f0ad4056e29e0a25d4b4dc4684bd45522058a6f18a16d1a234c51cd2ec32160fa7322d4eb764cbc474b7a088e88b80976b75a8b12028eb0c47501529664bb56322c4ab2dc99a6a3064e830a79bd6230c60aad4e42d6f1d1625baee0a8f18625daa205597c9352b21e59b0b2868d0b36a986fda0879294fd3e49e94190b54629fa51d016a8c57caac409aa4044e9358dc858a2ac53a76628d91843ac44b93333498c851ac30819996248e4228eb366b563226ea7a9c5042964735a79233e4a518aa79bdbc23e6b0b08dd3cd61b4c554c8dd3d4f3d28216d230beab5388f50cb34394328660d042ccc555a9e4f4727aa78aba18c1318c52a4b3162f910218b4f37b051e31c4798e6f20c9752c744f64e08d43d7c97a1aee0a2873512a3ec953148c2c50e61cdc8c90946cc12688d3c8a32c5fa811434cca1879a7cc54630c8725442912c5ac8b3254c582aac998a18faa52cd624dd4124a9ba674d3e65e584b11862c4fb5182b55929f))
(br 95
(k 9 15 0x29c53a66ab60c141fca705555b098d86f15a9990a4b5f5591b15b21494242929f54f535b8a90fac961be46190d16f4cca790983554f846d84b70cd55a440fa99306aa9f08755ab5f22b42de124d4b790a8242523556a82dd0e618b7ae9b48da3443ab492a527d2329991912e36922b784c344896222c6da0982fd64c8c50e12a791b4558611af946515478d52dc87568ae9fa2746aab46d53613230619233136856c254f7cc6c48df2133095bc56aa19c7d1224f9464c92e4b11a2661a3e497304fa9b1151326d3f88d3392ec364c2c3260a0a782b05565b89f09f4c9a227d4eab14eb7131435325350d2b6121fcbb3e8ab0fa6094d8498d4ec9090a829f3e85d9214054135a7d3219a9f0feb784b564613e12220c6ba0a7c3f6828760ac42450142646d51322ad3ec92824b8949929106d4ed0662b785c9c475822b61624f41133150998a9fc94a5c91c156e4549712191c144bc0455e465b94e2e43fa629d4bc7586474b72b442cee9388b5b8458e29f216c32dd2f236a91d10ead20207f1ae6a8756b542a4998085359a6a944870fa478ca994888b12e45b54539cd5ab70a322c9740887478b725daa11a61087859f4a763a7df24346d2ab1d21a45953290a76196e1e54630c872dd172314e438a92826d22d6f150de355054f89122d055b84695a8b11a569fd0ef913e49d0ec121239913187159b8b730d0994884c8d1d6a89110994cc4c186a5d932f)
(k 9 17 0x13f2344c12e4fc2646d516a6491e132ab2d49f66c2c54509a6909918a523684a645aa76be51d0b57ca3abe51d0b5292f692a257e362ee134d478bb51d2342d2513a9917691a170929d3f05109172a5859f21d5aa1323559a43962c32364b916d14684c9fc9494156a030b25246e9a4a63a21e024c44c898c6ca2809cd5af95a837a2c4f25c8493b0b13a7f11b22c9d23c4f5a8a9354de275513452e274993e454d44d11f2b13f94f1d07fa687f9189929468aa2a937861d450911da8a12d14b9d45c93a52854a3cd5a68aac8646355f2242a53e54146854b541c5863ea74b92952e9f828a925c919f35f0d528962aad348d8814361289a648da124584c934fe11af953a1c435325488b425023e5495886a8da534faa9a8c1498a2a1169921a2e9093ea45662828b4252f2964cbc2c6161bc6889f9bc2c2dd5a539a244c4551b48b342de99a8321afa16ad37846c850b4fbe556182b10dea50deab085a3d4a20df2b708dd3525528629473ec85257c89b60a7c11ad11a27f558970973e89768a3d6e2134f2123ea5c538faa50c253b053f2723a0b329cf72b0f929d1b1d588f90b1314a937acdaa2129710921d4a4692f4d07f3ebe56e1f45287d06f3ea95634d3043891e4d87123cde26d4e121a7a4aa929e3cac4faf94fcbe0ac7)))))
(br 130
(br 96
(k 9 15 0xd12fcb3186a7294598b361a545b94ac512f9584fa6c9b95641ade3e45d1f19227cc961cbe6a09f5397eab8c8ab30c9dadc5f91f4da7d2b9285994f274645b95661c4e7249455c9c4fa32bf0ab93853aae322ad8b4f17e53906294a7358a129d8620c509dd5646d373718685a821266f13ea78ccac5b830a7d36344a9a4ea7558a516e4da1464a55871fa69b420d1322641975422e449a841b5868f29c27e3e9b528b304fc7d366117e285666f16e95a2625d7223eb742d664bd1f4db0c2acc38c91f4da9d0a2566f157172565b94ad109b5288155a9d8b1d272354c521655afcde17e62aacc953842adda221e9c9929516e4be3a29d3e4e44dd461e8561c342ad062ae5642c20e4e43922930834964e5566eab5f86a96e5f5986293653d1347d193148797e9ba98555029f2464eab538b91263dacc42a9c9588da56719a92b8c92b4dc4bae6168f11d97a3e1335caa73987a6d869d)
(k 9 14 0x2c4c992a36a71525898a46d4e68cac5495625483186a7589926a8d15bc7c3265e8482363e47e134d5b87d142c3142629e5091175fda5aa9723e2acc3509a230cd14d855d3c61c7c9f5392514227c4dd43398db0d1e24a9ca5f131a31f51830e56286267726e95a3c42e5e5345cd5d9c93f0b9ba3e9b5ba9453e2e2454e1f4a7c5d923351d1a237c35624bd1f618a721a6f0cd688fa24cbb42cdf251a22172b46d62c347853cdf174bc23a859be2e1bc3da9e5ec9518a6c24d1151276832545c9ca4b0f2124acde42e4a5c837d1e2623a64a5725a6cbc2764a2568310fa0c969b1f5b8950b7a0c5c2dca7a4c814e81fe9e93106b75887f26d0b24c89add427d2569294111ba3a16952832593a2e4aca494992c2e5e6f2424a95243c5bc7c8992b2f50b0daab3186549624254a13685b0d3a156a11869b09d284912a527a7acc15691a7a3e26d3ea723a9c82a4f649d3d622ec9b4f93761a3e3622e272a53265f1313e64861a76733726a4764a23ac997c7d4623a4ec95271864193948468c6d254dcdc878d126e5f1305364ab324a9b978c509d50b0cab20c5361292a6e6e11a84a849da0c7d6e1f42448f27cfa61cdc61c7c4893abf03d944418de814eacc2727d4eb1424c832366f4684d9076329b1b3e8b726e2ae9e899bcc34ea85aaf9))
(br 100
(br 139
(k 8 13 0xc335461a8c378ab2fc4c1c41bd52a330cbb35c1c898c1a586d3f55644d7683083a7c83a266f35a3e28d1f0d68fc4d56ad0d65d84992e7d1768d14a2ed1a677e93147d5a11a6b0be4b8cd235421766f98d3d1f51897a3f4b1271b2ad82a71420e68d8391b4289da3644d4253a167d608a1ab4d51fa7ca631b15a1cc6f42b055641c8d89f83a144b8469ac7d4fb55763f4a9252a0a628d19a5694347c9bcc51af9066a4450a628d3588d53a165f10ba18918fa622b4358e68d84a5c4a88356b0546bf24e97a760febf079a58911fe869dc942fa2623ed543ca42266f21d472f226a1c9cba10f859574341ce61fa5ba172f10f0f0aa5bc7c0f34b23f4130a4e7f4491b146bb0bb338bb51c6446c4aaec50aadaa2ad5a7f1aa5691d518bb3392545636a90f228ea260849b048ed4676162a099d768dbf69eb3)
(br 133
(k 7 12 0x61cbc519561466b61c7c4f93726f3b24a84986424c38a94b299783e956793361e30451c763e9b02ab6737cec5052a92ca65e25cab1562552ec38f8b39bc97b0ca5a872587acc6695a26c5d81e66e6b51a7c429aa60a4cc21f260a6cb31aa60a4cfa2ccc1504519292ab3b59cbc46d5621292be4c151cdcdebf)
(k 9 15 0x305072b4838fd1faa160afc3057ea325635b0c84a4aaf84ba6a764252524f4d2120fe7d92ced2646d0e2568dd7c1ae568dd3586b30a530507928b3294c1113a0c1e1210ec12830726e839098f8a5928c186d35869b0ab8f97e4bd66838b344d073784dcbcbf99897acc5bc1e4a4dd2f47d0712e528b783a6cbf162b38491f283072cc2ce5e25c42ace3e5449b46e0ea161ca441d265b89f2dd5a25e9309128652b7598ad25e4fb044f8a35b8a6c045be92c197c953641c55c4c44d56ad15697a0ebf0a344d6e29497a769392accde2b4c12c4b3182305362c4979628525e2c676d50fd26e5e4bc6f44e76c1598948b39db5444e76c15fa4c43d362ec83ced7e9f083049c965224e76b35893b89adcfa3045fa7c43d362b54b94cbc599364bcb1162fd28c9392f7e8879f54ac1498bf4fcec136792268956aad4e18228cd71f0d7071571312f468a5102589428d7e9461f582a725e2c44055146ebea5cbe9a4bc972165223e8555acc1fa7b8fa2657d460f29716f0d63cdb63f4b43c528294d6c1a4a035f1432997a6d871d19a0fe5063eab56846c4c2de3ea316ebb1264396eb30a346a4abf1094699a9b3090744c838bb2ae26a1056c9d562b4c141e7624e5ebf1522ad3b9392f51d6eb3378b72fc49849cecfe495525bacc0714fc7c97c4e123063a27d1f2fc43a2621cf32f92a6cfa334ad13e630a33052624a8e99b074fcec4d49b49d5aab5386b41d130fa66a9c878a92de3eb3113429133e91b66a6d86f9)))
(br 106
(k 9 14 0x4953b27cb72670b11e4188d9bc9f58d0135c5c85a4a46d0b3791341c3056e833ea4c4392647d6e4f8b727e4a99a6c5b92b26d0b4b89d7c84d99d1b52895adc4fa6d0b6092b1ac97a529b83b0c898494cd44d6e6f5983fa9eb38b856be49aa865196f1711a598609ed36c38f8cd14a1fdf2ad112c50d641c5c3b86289d50be5066f1f2529820a5af97c6f27d42c39baac898bb479661bcc324a849870b9b8859f4a6c24549015291d5091d6089523b0159b0e3e051a863e6b11fa68ab60a0c2b54a6098625d768f05d9be9e12e61176a38f851cc33b42cbb47ace2f191064ac3ecec47c2d422c49506f569e5760ee18ac13e5066f558476168f61843cec3f526107135b8b74bcdf411569794352e17251562ee9f170f6959564ae16c359c3c14159b352a4352227c872455a4a5251462149128d822ac8759cd44a89f51a062e2ec51c2c254a159a1c7c9823e5769f16621b092cc7ec1d620f33b42d1b5094160a4cc22769f42c438bb4f9744fa2e85a04305071254fa1ef99d91d19487d0492a263e6529197892a6e9185a4cfa141609f23e66eab0f98d94652d672f18252d66559771725e146c19bc2cdebf)
(k 9 14 0x8726ca314114a1b48d28ccda0b463eab060a128bc7d4666c6426c3453659a950e66c3c55855c3c8795628d4a4bc7cee28c3062e3e8df1904bd45770f4791f23f191417e97245cd1a48870f24754da89ce4b0f598bb24c970de1c49d2548e9227d49b0443d2a292ad10f0f4764ab35fac429602878404768f8d88f43d761831309f60a9c7eacd5614629ab729a9ab06331f0a13b8a32dc52b05360c19988d095a6a94daa147cdc6096e304b7598c111f7ea343052aa524a4d5254c5fa2ce9ab147c3e16494fd29e8fb045196259a2627298bf42c52e29556c18fc6425efd156c1539361728f48411f4b92ac52f5989b0794dcbe0e2ec9b2ae270f8eb0c42d6e2c4a316246d4a8f11e4fb0445e3685add2621cad09094aad3ea7c849a29094620d0eb74d87d27423e3623e164d9d4a68a316e9aa3d3b0127d8615acd29d131822cd6e286a5226b756c5c27672275823344699ad15b92529d5b1f13645d4e3148fb454623f4b44c8f93e9d6088bb14cd1bc4e51a66b456e1fd1f22624a8d9ae2ea510684adc33a3646d4aa70ce8d8a32dd06899bd5b37558a742d174bc85976b114e9f0deab13621c732165da3e2e21cb1335a24e63e30c831a2ab10e66a6e6e21cbb2ae26b708ecec9dac52626d3e2b49d3456e19a9b61c1c20d135094e42cb75990b618b730c4e587211864f9e43e93a4cd5a874d887166b114e3450e54cb789ce42271d68d0d56c1878499768f043e167d49b04ad19a0d148c953a44c7117d170be8eb451a2349129c5092748887246366f5691d2764966e9aa829d24e42e6e29e6aad60aac496764d97617649c6c6f1f525478a910946b14a0a75462ad5a474ad26e1572742e829d60a7d7ef9)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H1_R1_H3_R1.H2 :=
  fun r h108 hp hmid h3 h15 =>
    OMA.W315FirstRed.closed_to 122 (by decide) OMA.W315FirstRed.r_bits122 OMA.W315FirstRed.b_bits122
      OMA.W315FirstRed.closed122 r h108 hp hmid h3 h15
