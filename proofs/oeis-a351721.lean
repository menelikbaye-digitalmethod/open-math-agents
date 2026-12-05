import OMAStatements.S_oeis_a351721

namespace OMA.A351721

open S_oeis_a351721

-- Lucas numbers

private theorem lucas_rec (k : ℕ) : lucas (k + 2) = lucas k + lucas (k + 1) := rfl

private theorem lucas_le_succ (k : ℕ) (hk : 1 ≤ k) : lucas k ≤ lucas (k + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have := lucas_rec j
  change lucas (j + 1) ≤ lucas (j + 2)
  omega

private theorem lucas_pos (k : ℕ) : 1 ≤ lucas k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k, ih with
    | 0, _ => decide
    | 1, _ => decide
    | k + 2, ih =>
      have h1 := ih k (by omega)
      rw [lucas_rec]
      omega

private theorem lucas_ge (k : ℕ) : k ≤ lucas (k + 1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k, ih with
    | 0, _ => decide
    | 1, _ => decide
    | k + 2, ih =>
      have h1 := ih k (by omega)
      have h2 : k + 1 ≤ lucas (k + 2) := ih (k + 1) (by omega)
      have h3 : lucas (k + 3) = lucas (k + 1) + lucas (k + 2) := lucas_rec (k + 1)
      have h4 := lucas_pos (k + 1)
      change k + 2 ≤ lucas (k + 3)
      omega

private theorem lucas_sum (w : ℕ) : (∑ i ∈ Finset.range w, lucas i) + 1 = lucas (w + 1) := by
  induction w with
  | zero => simp [lucas]
  | succ w ih =>
    rw [Finset.sum_range_succ]
    have := lucas_rec w
    change _ = lucas (w + 2)
    omega

-- Sums and counts over the first `w` bits

private def wsum (w R : ℕ) : ℕ := ∑ i ∈ (Finset.range w).filter (fun i => R.testBit i), lucas i

private def wpop (w R : ℕ) : ℕ := ((Finset.range w).filter (fun i => R.testBit i)).card

private def TV (w R : ℕ) : Prop :=
  ∀ i, i + 1 < w → R.testBit i = true ∨ R.testBit (i + 1) = true

private theorem filter_succ (w R : ℕ) :
    (Finset.range (w + 1)).filter (fun i => R.testBit i) =
      if R.testBit w = true then insert w ((Finset.range w).filter (fun i => R.testBit i))
      else (Finset.range w).filter (fun i => R.testBit i) := by
  rw [Finset.range_add_one, Finset.filter_insert]

private theorem wsum_succ (w R : ℕ) :
    wsum (w + 1) R = wsum w R + (if R.testBit w = true then lucas w else 0) := by
  unfold wsum
  rw [filter_succ]
  split_ifs with h
  · rw [Finset.sum_insert (by simp), Nat.add_comm]
  · rw [Nat.add_zero]

private theorem wpop_succ (w R : ℕ) :
    wpop (w + 1) R = wpop w R + (if R.testBit w = true then 1 else 0) := by
  unfold wpop
  rw [filter_succ]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rw [Nat.add_zero]

private theorem filter_congr' {w A B : ℕ} (h : ∀ i < w, A.testBit i = B.testBit i) :
    (Finset.range w).filter (fun i => A.testBit i) =
      (Finset.range w).filter (fun i => B.testBit i) := by
  apply Finset.filter_congr
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

private theorem wsum_congr {w A B : ℕ} (h : ∀ i < w, A.testBit i = B.testBit i) :
    wsum w A = wsum w B := by
  unfold wsum
  rw [filter_congr' h]

private theorem wpop_congr {w A B : ℕ} (h : ∀ i < w, A.testBit i = B.testBit i) :
    wpop w A = wpop w B := by
  unfold wpop
  rw [filter_congr' h]

private theorem pow_le_pow' {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by norm_num) h

private theorem wsum_high {w R : ℕ} (h : R < 2 ^ w) (k : ℕ) : wsum (w + k) R = wsum w R := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, wsum_succ, ih,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le h (pow_le_pow' (by omega)))]
    simp

private theorem wpop_high {w R : ℕ} (h : R < 2 ^ w) (k : ℕ) : wpop (w + k) R = wpop w R := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, wpop_succ, ih,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le h (pow_le_pow' (by omega)))]
    simp

private theorem wsum_le (w R : ℕ) : wsum w R + 1 ≤ lucas (w + 1) := by
  rw [← lucas_sum w]
  have : wsum w R ≤ ∑ i ∈ Finset.range w, lucas i :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  omega

private theorem low_bits {k R0 i : ℕ} (hi : i < k) : (2 ^ k + R0).testBit i = R0.testBit i :=
  Nat.testBit_two_pow_add_gt hi R0

private theorem top_bit {k R0 : ℕ} (h : R0 < 2 ^ k) : (2 ^ k + R0).testBit k = true := by
  rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow h]
  rfl

private theorem split_true {k R : ℕ} (h : R < 2 ^ (k + 1)) (hb : R.testBit k = true) :
    ∃ R0, R0 < 2 ^ k ∧ R = 2 ^ k + R0 := by
  have h1 := Nat.ge_two_pow_of_testBit hb
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  exact ⟨R - 2 ^ k, by omega, by omega⟩

private theorem split_false {k R : ℕ} (h : R < 2 ^ (k + 1)) (hb : R.testBit k = false) :
    R < 2 ^ k := by
  by_contra hc
  have := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) h
  rw [hb] at this
  exact Bool.false_ne_true this

private theorem wsum_top {k R0 : ℕ} (h : R0 < 2 ^ k) :
    wsum (k + 1) (2 ^ k + R0) = wsum k R0 + lucas k := by
  rw [wsum_succ, top_bit h, wsum_congr (w := k) (A := 2 ^ k + R0) (B := R0)
    (fun i hi => low_bits hi)]
  simp

private theorem wpop_top {k R0 : ℕ} (h : R0 < 2 ^ k) :
    wpop (k + 1) (2 ^ k + R0) = wpop k R0 + 1 := by
  rw [wpop_succ, top_bit h, wpop_congr (w := k) (A := 2 ^ k + R0) (B := R0)
    (fun i hi => low_bits hi)]
  simp

-- Minimal tails

/-- Digit counts of the minimal tails of width `w`, indexed by the sum minus `lucas (w - 1)`. -/
private def T : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | 2 => [1, 1, 2]
  | w + 3 => (T (w + 1)).map (1 + ·) ++ (T (w + 2)).map (1 + ·)

private theorem T3 (w : ℕ) : T (w + 3) = (T (w + 1)).map (1 + ·) ++ (T (w + 2)).map (1 + ·) :=
  rfl

private theorem T_len (w : ℕ) : (T (w + 1)).length = lucas (w + 1) := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    match w, ih with
    | 0, _ => rfl
    | 1, _ => rfl
    | w + 2, ih =>
      have h1 := ih w (by omega)
      have h2 := ih (w + 1) (by omega)
      have := lucas_rec (w + 1)
      rw [show w + 2 + 1 = w + 3 from rfl, T3]
      simp only [List.length_append, List.length_map]
      change _ = lucas (w + 1 + 2)
      change (T (w + 1)).length + (T (w + 1 + 1)).length = _
      omega

private theorem getD_map_one {l : List ℕ} {i : ℕ} (h : i < l.length) :
    ((l.map (1 + ·))[i]?).getD 0 = (l[i]?).getD 0 + 1 := by
  rw [List.getElem?_map, List.getElem?_eq_getElem h]
  simp [Nat.add_comm]

private theorem tail (w : ℕ) : ∀ r, lucas w ≤ r → r < lucas (w + 2) →
    ∃ R, R < 2 ^ (w + 1) ∧ TV (w + 1) R ∧ wsum (w + 1) R = r ∧
      wpop (w + 1) R = ((T (w + 1))[r - lucas w]?).getD 0 ∧
      ∀ R', R' < 2 ^ (w + 1) → TV (w + 1) R' → wsum (w + 1) R' = r → R ≤ R' := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro r hr1 hr2
    match w, ih, hr1, hr2 with
    | 0, _, hr1, hr2 =>
      change 2 ≤ r at hr1
      change r < 3 at hr2
      obtain rfl : r = 2 := by omega
      refine ⟨1, by norm_num, fun i hi => by omega, by decide, by decide, ?_⟩
      intro R' h1 _ h3
      change R' < 2 at h1
      interval_cases R' <;> revert h3 <;> decide
    | 1, _, hr1, hr2 =>
      change 1 ≤ r at hr1
      change r < 4 at hr2
      interval_cases r
      · refine ⟨2, by norm_num, ?_, by decide, by decide, ?_⟩
        · intro i hi
          have hi' : i = 0 := by omega
          subst hi'
          decide
        · intro R' h1 _ h3
          change R' < 4 at h1
          interval_cases R' <;> revert h3 <;> decide
      · refine ⟨1, by norm_num, ?_, by decide, by decide, ?_⟩
        · intro i hi
          have hi' : i = 0 := by omega
          subst hi'
          decide
        · intro R' h1 _ h3
          change R' < 4 at h1
          interval_cases R' <;> revert h3 <;> decide
      · refine ⟨3, by norm_num, ?_, by decide, by decide, ?_⟩
        · intro i hi
          have hi' : i = 0 := by omega
          subst hi'
          decide
        · intro R' h1 _ h3
          change R' < 4 at h1
          interval_cases R' <;> revert h3 <;> decide
    | w + 2, ih, hr1, hr2 =>
      have L1 : lucas (w + 2) = lucas w + lucas (w + 1) := lucas_rec w
      have L2 : lucas (w + 3) = lucas (w + 1) + lucas (w + 2) := lucas_rec (w + 1)
      have L3 : lucas (w + 4) = lucas (w + 2) + lucas (w + 3) := lucas_rec (w + 2)
      have hr2' : r < lucas (w + 4) := hr2
      have p1 : 2 ^ (w + 2) = 2 * 2 ^ (w + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have p2 : 2 ^ (w + 2 + 1) = 2 * 2 ^ (w + 2) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hlenA : (T (w + 1)).length = lucas (w + 1) := T_len w
      have hlenB : (T (w + 2)).length = lucas (w + 2) := T_len (w + 1)
      by_cases hc : r < lucas (w + 3)
      · obtain ⟨R0, h0, tv0, s0, c0, m0⟩ :=
          ih w (by omega) (r - lucas (w + 1)) (by omega) (show r - lucas (w + 1) < lucas (w + 2) by omega)
        have hR : 2 ^ (w + 1) + R0 < 2 ^ (w + 2) := by omega
        refine ⟨2 ^ (w + 1) + R0, by omega, ?_, ?_, ?_, ?_⟩
        · intro i hi
          rcases (show i + 1 < w + 1 ∨ i = w ∨ i = w + 1 by omega) with h | h | h
          · rw [low_bits (by omega), low_bits (by omega)]
            exact tv0 i h
          · subst h
            right
            exact top_bit h0
          · subst h
            left
            exact top_bit h0
        · rw [wsum_high (w := w + 2) hR 1, wsum_top h0, s0]
          omega
        · rw [wpop_high (w := w + 2) hR 1, wpop_top h0, c0, show w + 2 + 1 = w + 3 from rfl, T3,
            List.getElem?_append_left (by simp only [List.length_map]; omega),
            getD_map_one (by omega), show r - lucas (w + 1) - lucas w = r - lucas (w + 2) by omega]
        · intro R' h1 h2 h3
          by_cases hb : R'.testBit (w + 2) = true
          · have := Nat.ge_two_pow_of_testBit hb
            omega
          · have hb' : R'.testBit (w + 2) = false := by simpa using hb
            have hlt := split_false (k := w + 2) h1 hb'
            have hb1 : R'.testBit (w + 1) = true := by
              rcases h2 (w + 1) (by omega) with h | h
              · exact h
              · rw [hb'] at h
                exact absurd h (by decide)
            obtain ⟨R0', h0', rfl⟩ := split_true (k := w + 1) hlt hb1
            have tv' : TV (w + 1) R0' := by
              intro i hi
              have := h2 i (by omega)
              rwa [low_bits (by omega), low_bits (by omega)] at this
            have s' : wsum (w + 1) R0' = r - lucas (w + 1) := by
              rw [wsum_high (w := w + 2) hlt 1, wsum_top h0'] at h3
              omega
            have := m0 R0' h0' tv' s'
            omega
      · obtain ⟨R0, h0, tv0, s0, c0, m0⟩ :=
          ih (w + 1) (by omega) (r - lucas (w + 2)) (show lucas (w + 1) ≤ r - lucas (w + 2) by omega)
            (show r - lucas (w + 2) < lucas (w + 3) by omega)
        have h0' : R0 < 2 ^ (w + 2) := h0
        have s0' : wsum (w + 2) R0 = r - lucas (w + 2) := s0
        have c0' : wpop (w + 2) R0 = ((T (w + 2))[r - lucas (w + 2) - lucas (w + 1)]?).getD 0 := c0
        refine ⟨2 ^ (w + 2) + R0, by omega, ?_, ?_, ?_, ?_⟩
        · intro i hi
          rcases (show i + 1 < w + 2 ∨ i = w + 1 by omega) with h | h
          · rw [low_bits (by omega), low_bits (by omega)]
            exact tv0 i h
          · subst h
            right
            exact top_bit h0'
        · rw [wsum_top h0', s0']
          omega
        · rw [wpop_top h0', c0', show w + 2 + 1 = w + 3 from rfl, T3,
            List.getElem?_append_right (by simp only [List.length_map]; omega),
            getD_map_one (by simp only [List.length_map]; omega)]
          simp only [List.length_map]
          rw [hlenA]
        · intro R' h1 h2 h3
          by_cases hb : R'.testBit (w + 2) = true
          · obtain ⟨R0', h0'', rfl⟩ := split_true (k := w + 2) h1 hb
            have tv' : TV (w + 2) R0' := by
              intro i hi
              have := h2 i (by omega)
              rwa [low_bits (by omega), low_bits (by omega)] at this
            have s' : wsum (w + 2) R0' = r - lucas (w + 2) := by
              rw [wsum_top h0''] at h3
              omega
            have := m0 R0' h0'' tv' s'
            omega
          · have hb' : R'.testBit (w + 2) = false := by simpa using hb
            have hlt := split_false (k := w + 2) h1 hb'
            rw [wsum_high (w := w + 2) hlt 1] at h3
            have := wsum_le (w + 2) R'
            change _ ≤ lucas (w + 3) at this
            omega

-- The lazy representation

private theorem oneBits_sum (m : ℕ) :
    (∑ i ∈ oneBits m, lucas i) = wsum (m.log2 + 1) m := rfl

private theorem oneBits_card (m : ℕ) : (oneBits m).card = wpop (m.log2 + 1) m := rfl

private theorem card_eq (t n mask : ℕ) (ht : 1 ≤ t) (h1 : lucas (t + 1) ≤ n)
    (h2 : n < lucas (t + 2)) (hm : IsLazyRepresentation n mask) :
    (oneBits mask).card = ((T (t + 1))[n - lucas t]?).getD 0 := by
  have hLt : lucas t ≤ lucas (t + 1) := lucas_le_succ t ht
  obtain ⟨R, hR, tvR, sR, cR, mR⟩ := tail t n (by omega) h2
  have p : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
  have hRge : 2 ^ t ≤ R := by
    by_contra hc
    have e := wsum_high (w := t) (R := R) (by omega) 1
    have := wsum_le t R
    omega
  have hR0 : R ≠ 0 := by
    have := Nat.one_le_two_pow (n := t)
    omega
  have hlogR : R.log2 = t := (Nat.log2_eq_iff hR0).2 ⟨hRge, hR⟩
  have hmem : R ∈ {m : ℕ | (∑ i ∈ oneBits m, lucas i) = n ∧
      ∀ i < m.log2, m.testBit i = true ∨ m.testBit (i + 1) = true} := by
    refine ⟨?_, ?_⟩
    · rw [oneBits_sum, hlogR]
      exact sR
    · rw [hlogR]
      intro i hi
      exact tvR i (by omega)
  have hle : mask ≤ R := hm.2 hmem
  obtain ⟨hs, hv⟩ := hm.1
  rw [oneBits_sum] at hs
  have hn1 : 1 ≤ n := le_trans (lucas_pos (t + 1)) h1
  have hm0 : mask ≠ 0 := by
    rintro rfl
    simp [wsum] at hs
    omega
  have hmge : 2 ^ t ≤ mask := by
    by_contra hc
    have hlog : mask.log2 < t := (Nat.log2_lt hm0).2 (by omega)
    have hk : mask < 2 ^ (mask.log2 + 1) := Nat.lt_log2_self
    have e := wsum_high hk (t - (mask.log2 + 1))
    rw [show mask.log2 + 1 + (t - (mask.log2 + 1)) = t by omega] at e
    have := wsum_le t mask
    omega
  have hlogm : mask.log2 = t := (Nat.log2_eq_iff hm0).2 ⟨hmge, by omega⟩
  rw [hlogm] at hs hv
  have hge : R ≤ mask := mR mask (by omega) (fun i hi => hv i (by omega)) hs
  have he : mask = R := by omega
  rw [oneBits_card, he, hlogR, cR]

-- Windows of four

private def Hits (w : List ℕ) (k x : ℕ) : Prop :=
  ∀ j < 4, (k + (w[j]?).getD 0) ∣ x + j

private theorem equal_bound {a x i j : ℕ} (h : i < j)
    (hi : a ∣ x + i) (hj : a ∣ x + j) : a ≤ j - i := by
  have hd := Nat.dvd_sub hj hi
  rw [show x + j - (x + i) = j - i by omega] at hd
  exact Nat.le_of_dvd (by omega) hd

private theorem even_index {a b : ℕ} (h : a ∣ b) :
    a % 2 = 0 → b % 2 = 0 := by
  intro ha
  exact Nat.dvd_iff_mod_eq_zero.mp (dvd_trans (Nat.dvd_iff_mod_eq_zero.mpr ha) h)

-- Equal divisors divide the gap between their indices. Even divisors force even indices.
private def constraints (a b c d x : ℕ) : Prop :=
  (a = b → a ≤ 1) ∧
  (a = c → a ≤ 2) ∧
  (a = d → a ≤ 3) ∧
  (b = c → b ≤ 1) ∧
  (b = d → b ≤ 2) ∧
  (c = d → c ≤ 1) ∧
  (a % 2 = 0 → (x + 0) % 2 = 0) ∧
  (b % 2 = 0 → (x + 1) % 2 = 0) ∧
  (c % 2 = 0 → (x + 2) % 2 = 0) ∧
  (d % 2 = 0 → (x + 3) % 2 = 0)

private theorem hits_constraints {w : List ℕ} {k x : ℕ} (h : Hits w k x) :
    constraints
      (k + (w[0]?).getD 0) (k + (w[1]?).getD 0) (k + (w[2]?).getD 0)
      (k + (w[3]?).getD 0) x := by
  unfold constraints
  refine ⟨fun he => equal_bound (i := 0) (j := 1) (by decide) (h 0 (by decide)) (he.symm ▸ h 1 (by decide)),
    fun he => equal_bound (i := 0) (j := 2) (by decide) (h 0 (by decide)) (he.symm ▸ h 2 (by decide)),
    fun he => equal_bound (i := 0) (j := 3) (by decide) (h 0 (by decide)) (he.symm ▸ h 3 (by decide)),
    fun he => equal_bound (i := 1) (j := 2) (by decide) (h 1 (by decide)) (he.symm ▸ h 2 (by decide)),
    fun he => equal_bound (i := 1) (j := 3) (by decide) (h 1 (by decide)) (he.symm ▸ h 3 (by decide)),
    fun he => equal_bound (i := 2) (j := 3) (by decide) (h 2 (by decide)) (he.symm ▸ h 3 (by decide)),
    even_index (h 0 (by decide)),
    even_index (h 1 (by decide)),
    even_index (h 2 (by decide)),
    even_index (h 3 (by decide))⟩

private def Good (l : List ℕ) (k x : ℕ) : Prop :=
  ∀ i, i + 4 ≤ l.length → ¬ Hits ((l.drop i).take 4) k (x + i)

private theorem good_map {l : List ℕ} {k x t : ℕ} (h : Good l (k + t) x) :
    Good (l.map (t + ·)) k x := by
  intro i hi hit
  simp only [List.length_map] at hi
  apply h i hi
  intro j hj
  have hh := hit j hj
  rw [← List.map_drop, ← List.map_take, List.getElem?_map] at hh
  have hlen : j < ((l.drop i).take 4).length := by
    simp only [List.length_take, List.length_drop]
    omega
  rw [List.getElem?_eq_getElem hlen] at hh ⊢
  simpa [Nat.add_assoc] using hh

private def tail3 (l : List ℕ) := l.drop (l.length - 3)

private def Boundary (a b : List ℕ) (k : ℕ) : Prop :=
  ∀ j < 3, ∀ x, ¬ Hits (((a ++ b).drop j).take 4) k x

private theorem good_append {a b : List ℕ} {k x : ℕ}
    (ha : 3 ≤ a.length)
    (ga : Good a k x) (gb : Good b k (x + a.length))
    (gc : Boundary (tail3 a) (b.take 3) k) : Good (a ++ b) k x := by
  intro i hi hit
  simp only [List.length_append] at hi
  by_cases hleft : i + 4 ≤ a.length
  · apply ga i hleft
    rw [List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp; omega)] at hit
    exact hit
  by_cases hright : a.length ≤ i
  · have hd : i = a.length + (i - a.length) := by omega
    rw [hd, ← List.drop_drop, List.drop_append_length] at hit
    exact gb (i - a.length) (by omega) (by simpa [Nat.add_assoc] using hit)
  · let j := i - (a.length - 3)
    have hj : j < 3 := by dsimp [j]; omega
    have he : a.length - 3 + j = i := by dsimp [j]; omega
    apply gc j hj (x + i)
    unfold tail3
    have ht : 4 - ((a.drop (a.length - 3)).drop j).length ≤ 3 := by
      simp only [List.length_drop]
      omega
    rw [List.drop_append_of_le_length (by simp; omega), List.take_append, List.take_take,
      Nat.min_eq_left ht, List.drop_drop, he]
    rw [List.drop_append_of_le_length (by omega), List.take_append] at hit
    simpa only [List.drop_drop, he] using hit

private theorem tail_append {a b : List ℕ} (h : 3 ≤ b.length) :
    tail3 (a ++ b) = tail3 b := by
  unfold tail3
  rw [List.length_append, show a.length + b.length - 3 = a.length + (b.length - 3) by omega,
    ← List.drop_drop, List.drop_append_length]

private theorem tail_map (t : ℕ) (a : List ℕ) :
    tail3 (a.map (t + ·)) = (tail3 a).map (t + ·) := by
  simp only [tail3, List.length_map, List.map_drop]

private theorem map_add (a b : ℕ) (l : List ℕ) :
    (l.map (a + ·)).map (b + ·) = l.map ((a + b) + ·) := by
  rw [List.map_map]
  congr 1
  funext v
  simp only [Function.comp_apply]
  omega

private theorem T_three (w : ℕ) (hw : 2 ≤ w) : 3 ≤ (T w).length := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  rw [T_len]
  rcases (show v = 1 ∨ v = 2 ∨ 3 ≤ v by omega) with h | h | h
  · subst h
    decide
  · subst h
    decide
  · have := lucas_ge v
    omega

private theorem tail_T (w : ℕ) :
    tail3 (T (w + 3)) = (tail3 (T (w + 2))).map (1 + ·) := by
  rw [T3, tail_append (by simpa using T_three (w + 2) (by omega)), tail_map]

private theorem tail_iter (u : ℕ) : tail3 (T (2 + u)) = [1, 1, 2].map (u + ·) := by
  induction u with
  | zero => decide
  | succ u ih =>
    rw [show 2 + (u + 1) = u + 3 by omega, tail_T, show u + 2 = 2 + u by omega, ih, map_add]

private theorem head_T (w : ℕ) (hw : 1 ≤ w) :
    (T (w + 3)).take 3 = ((T (w + 1)).take 3).map (1 + ·) := by
  have h : 3 ≤ ((T (w + 1)).map (1 + ·)).length := by simpa using T_three (w + 1) (by omega)
  rw [T3, List.take_append_of_le_length h, List.map_take]

private theorem head_iter (r s : ℕ) (hr : 2 ≤ r) :
    (T (r + 2 * s)).take 3 = ((T r).take 3).map (s + ·) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show r + 2 * (s + 1) = (r + 2 * s - 1) + 3 by omega, head_T _ (by omega),
      show r + 2 * s - 1 + 1 = r + 2 * s by omega, ih, map_add]

-- The join of the blocks of widths a and a + 1, both shifted by one.
private theorem boundary (a k : ℕ) (ha : 2 ≤ a) :
    Boundary (tail3 ((T a).map (1 + ·))) (((T (a + 1)).map (1 + ·)).take 3) k := by
  rw [tail_map, ← List.map_take]
  obtain ⟨u, rfl⟩ : ∃ u, a = 2 + u := ⟨a - 2, by omega⟩
  rw [tail_iter]
  obtain ⟨s, h | h⟩ : ∃ s, u = 2 * s ∨ u = 2 * s + 1 := ⟨u / 2, by omega⟩
  · rw [show 2 + u + 1 = 3 + 2 * s by omega, head_iter 3 s (by norm_num),
      show (T 3).take 3 = [2, 2, 2] from rfl]
    intro j hj x hit
    have hc := hits_constraints hit
    interval_cases j <;> simp [constraints] at hc <;> omega
  · rw [show 2 + u + 1 = 2 + 2 * (s + 1) by omega, head_iter 2 (s + 1) le_rfl,
      show (T 2).take 3 = [1, 1, 2] from rfl]
    intro j hj x hit
    have hc := hits_constraints hit
    interval_cases j <;> simp [constraints] at hc <;> omega


private theorem good_small (n k x : ℕ) (hn : n ≤ 3) (_hk : 1 ≤ k) : Good (T n) k x := by
  intro i hi hit
  have hc := hits_constraints hit
  interval_cases n
  · change i + 4 ≤ 0 at hi
    omega
  · change i + 4 ≤ 1 at hi
    omega
  · change i + 4 ≤ 3 at hi
    omega
  · change i + 4 ≤ 4 at hi
    have hi' : i = 0 := by omega
    subst hi'
    rw [show T 3 = [2, 2, 2, 3] from rfl] at hc
    simp [constraints] at hc

private theorem good_T (n : ℕ) : ∀ k x, 1 ≤ k → Good (T n) k x := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k x hk
    by_cases hn : n ≤ 3
    · exact good_small n k x hn hk
    obtain ⟨w, rfl⟩ : ∃ w, n = w + 3 := ⟨n - 3, by omega⟩
    have ha : 3 ≤ ((T (w + 1)).map (1 + ·)).length := by
      simpa using T_three (w + 1) (by omega)
    rw [T3]
    apply good_append ha
    · exact good_map (ih (w + 1) (by omega) _ _ (by omega))
    · exact good_map (ih (w + 2) (by omega) _ _ (by omega))
    · exact boundary (w + 1) k (by omega)

-- The digit-sum sequence from 3 on

private def D (t : ℕ) : List ℕ := (T t).map (1 + ·)

private def Q (m : ℕ) : List ℕ := (List.range m).flatMap (fun t => D (t + 1))

private theorem q_succ (m : ℕ) : Q (m + 1) = Q m ++ D (m + 1) := by
  unfold Q
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]

private theorem q_len (m : ℕ) : (Q m).length + 3 = lucas (m + 2) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [q_succ, List.length_append]
    simp only [D, List.length_map]
    rw [T_len]
    have e : lucas (m + 3) = lucas (m + 1) + lucas (m + 2) := lucas_rec (m + 1)
    show _ = lucas (m + 3)
    omega

private theorem good_q (m : ℕ) : Good (Q m) 0 3 := by
  induction m with
  | zero =>
    intro i hi
    change i + 4 ≤ 0 at hi
    omega
  | succ m ih =>
    by_cases hm : m ≤ 1
    · intro i hi hit
      have hc := hits_constraints hit
      interval_cases m
      · change i + 4 ≤ 1 at hi
        omega
      · change i + 4 ≤ 4 at hi
        have hi' : i = 0 := by omega
        subst hi'
        rw [show Q (1 + 1) = [2, 2, 2, 3] from rfl] at hc
        simp [constraints] at hc
    · obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
      have hb : 3 ≤ ((T (r + 1)).map (1 + ·)).length := by
        simpa using T_three (r + 1) (by omega)
      have hlen : 3 ≤ (Q (r + 1)).length := by
        rw [q_succ, List.length_append]
        unfold D
        omega
      rw [q_succ (r + 1)]
      refine good_append hlen ih (good_map (good_T (r + 1 + 1) 1 _ le_rfl)) ?_
      rw [q_succ]
      unfold D
      rw [tail_append hb]
      exact boundary (r + 1) 0 (by omega)

private theorem digit (t : ℕ) : ∀ n mask, 3 ≤ n → n < lucas (t + 2) →
    IsLazyRepresentation n mask → (oneBits mask).card = ((Q t)[n - 3]?).getD 0 := by
  induction t with
  | zero =>
    intro n mask h1 h2
    change n < 3 at h2
    omega
  | succ t ih =>
    intro n mask h1 h2 hm
    have hq := q_len t
    by_cases hlt : n < lucas (t + 2)
    · rw [ih n mask h1 hlt hm, q_succ, List.getElem?_append_left (by omega)]
    · have f0 : lucas (t + 1 + 1) = lucas (t + 2) := rfl
      rw [card_eq (t + 1) n mask (by omega) (by omega) h2 hm, q_succ,
        List.getElem?_append_right (by omega)]
      cases t with
      | zero =>
        change n < 4 at h2
        have hn : n = 3 := by
          change ¬ n < 3 at hlt
          omega
        subst hn
        rfl
      | succ s =>
        have e1 : lucas (s + 3) = lucas (s + 1) + lucas (s + 2) := lucas_rec (s + 1)
        have e2 : (T (s + 1)).length = lucas (s + 1) := T_len s
        have hq' : (Q (s + 1)).length + 3 = lucas (s + 3) := hq
        have hlt' : lucas (s + 3) ≤ n := by
          have : ¬ n < lucas (s + 3) := hlt
          omega
        have f1 : lucas (s + 1 + 1) = lucas (s + 2) := rfl
        rw [show s + 1 + 1 + 1 = s + 3 from rfl, T3,
          List.getElem?_append_right (by simp only [List.length_map]; omega)]
        simp only [List.length_map, e2]
        unfold D
        rw [show n - lucas (s + 1 + 1) - lucas (s + 1) = n - 3 - (Q (s + 1)).length by omega]

private theorem solve : ∀ n : ℕ, ¬ ∀ i : Fin 4, IsLazyLucasNiven (n + i.val) := by
  intro n h
  have hn : 0 < n := by
    have := (h 0).1
    simpa using this
  by_cases hsmall : n ≤ 2
  · obtain ⟨_, mask, hm, hd⟩ := h ⟨3 - n, by omega⟩
    have e : n + (3 - n) = 3 := by omega
    simp only [e] at hm hd
    have hc := card_eq 1 3 mask le_rfl (by decide) (by decide) hm
    rw [hc] at hd
    exact absurd hd (by decide)
  · have hl : (Q (n + 3)).length + 3 = lucas (n + 5) := q_len (n + 3)
    have hg : n + 4 ≤ lucas (n + 5) := lucas_ge (n + 4)
    refine good_q (n + 3) (n - 3) (by omega) ?_
    intro j hj
    obtain ⟨_, mask, hm, hd⟩ := h ⟨j, hj⟩
    have hm' : IsLazyRepresentation (n + j) mask := hm
    have hd' : (oneBits mask).card ∣ n + j := hd
    rw [digit (n + 3) (n + j) mask (by omega) (by change n + j < lucas (n + 5); omega) hm'] at hd'
    rw [List.getElem?_take_of_lt hj, List.getElem?_drop, Nat.zero_add,
      show 3 + (n - 3) + j = n + j by omega, show n - 3 + j = n + j - 3 by omega]
    exact hd'

end OMA.A351721

theorem OMA.solution : type_of% @OMA.S_oeis_a351721.main :=
  OMA.A351721.solve
