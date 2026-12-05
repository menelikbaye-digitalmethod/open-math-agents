import OMAStatements.S_oeis_a282984

-- Credit: @eskrishnaram-ai
-- Split the two independent digit relations on the reflected half-axis.
-- The first 14 positions stay fixed after four ticks. Positions at distance at
-- least 10 from the origin are copied four lattice positions outward.

open PowerSeries

namespace OMA.R_oeis_a282984_R1

open OMA.S_oeis_a282984

def H1 : Prop :=
  ∀ t x : ℕ, 30 ≤ t → x < 14 → cell 541 (t+4) x 0 = cell 541 t x 0

def H2 : Prop :=
  ∀ t x : ℕ, 30 ≤ t → 10 ≤ x → x ≤ t →
    cell 541 (t+4) (↑(x+4)) 0 = cell 541 t x 0


section

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 10000 in
private theorem rule541_generatingFunction
    (f : ℕ → ℚ)
    (hinit : ∀ n : ℕ, n < 34 → f n = ([
  1,
  10,
  100,
  1001,
  10010,
  100100,
  1001011,
  10010001,
  100101100,
  1001000011,
  10010111101,
  100100011110,
  1001011000100,
  10010000111001,
  100101111010010,
  1001000111100100,
  10010110001010011,
  100100001110101001,
  1001011110100000100,
  10010001111001111011,
  100101100010100010001,
  1001000011101011100100,
  10010111101000001010011,
  100100011110011100100001,
  1001011000101000001001100,
  10010000111010111100110011,
  100101111010000011011001101,
  1001000111100111000100110010,
  10010110001010000011011001100,
  100100001110101111100100110011,
  1001011110100000111011011001101,
  10010001111001110010100100110010,
  100101100010100000101011011001100,
  1001000011101011111000100100110011
] : List ℚ).getD n 0)
    (hrec : ∀ n : ℕ, 34 ≤ n → f n = 10001 * f (n - 4) - 10000 * f (n - 8)) :
    PowerSeries.mk f * (10000 * X ^ 8 - 10001 * X ^ 4 + 1 : PowerSeries ℚ) =
      (-1000000000000 * X ^ 33 - 9100000000000 * X ^ 32 + 9099899910000 * X ^ 31 + 900089100000 * X ^ 30 + 98900890000 * X ^ 29 + 1099010000 * X ^ 28 - 889889991 * X ^ 27 + 910881090 * X ^ 26 + 98019911 * X ^ 25 - 98908901 * X ^ 24 - 10121010 * X ^ 23 + 109911 * X ^ 22 + 999099 * X ^ 21 - 110010 * X ^ 20 + 110911 * X ^ 19 - 99910 * X ^ 18 + 90000 * X ^ 17 + 9911 * X ^ 16 - 1010 * X ^ 15 - 1091 * X ^ 14 + 990 * X ^ 13 - 1000 * X ^ 12 + 1109 * X ^ 11 + 90 * X ^ 10 - 89 * X ^ 9 + 1090 * X ^ 8 - 1000 * X ^ 7 + 911 * X ^ 6 + 90 * X ^ 5 + 9 * X ^ 4 + 1001 * X ^ 3 + 100 * X ^ 2 + 10 * X + 1 : PowerSeries ℚ) := by
  have coeffNat (k m n : ℕ) [k.AtLeastTwo] :
      coeff n ((ofNat(k) : PowerSeries ℚ) * X ^ m) =
        if n = m then (ofNat(k) : ℚ) else 0 := by
    change coeff n ((k : PowerSeries ℚ) * X ^ m) = if n = m then (k : ℚ) else 0
    rw [← map_natCast (C : ℚ →+* PowerSeries ℚ), coeff_C_mul_X_pow]
  have coeffNeg (k m n : ℕ) [k.AtLeastTwo] :
      coeff n ((-(ofNat(k) : PowerSeries ℚ)) * X ^ m) =
        if n = m then -(ofNat(k) : ℚ) else 0 := by
    rw [neg_mul, map_neg, coeffNat]
    split_ifs <;> simp
  have coeffSingle (k n : ℕ) [k.AtLeastTwo] :
      coeff n ((ofNat(k) : PowerSeries ℚ) * X) =
        if n = 1 then (ofNat(k) : ℚ) else 0 := by
    rw [← pow_one (X : PowerSeries ℚ), coeffNat]
  have coeffShift (k m n : ℕ) [k.AtLeastTwo] :
      coeff n (mk f * ((ofNat(k) : PowerSeries ℚ) * X ^ m)) =
        if m ≤ n then (ofNat(k) : ℚ) * f (n-m) else 0 := by
    change coeff n (mk f * ((k : PowerSeries ℚ) * X ^ m)) =
      if m ≤ n then (k : ℚ) * f (n-m) else 0
    rw [← map_natCast (C : ℚ →+* PowerSeries ℚ), mul_comm (mk f) (C _ * _), mul_assoc,
      coeff_C_mul, coeff_X_pow_mul']
    simp only [coeff_mk]
    split_ifs <;> simp
  ext n
  simp only [mul_add (mk f), mul_sub (mk f), mul_one, map_add, map_sub, coeff_mk,
    coeffShift, coeffNat, coeffNeg, coeffSingle, coeff_one]
  by_cases hn : n < 34
  · rw [hinit n hn, hinit (n-4) (by omega), hinit (n-8) (by omega)]
    interval_cases n <;> norm_num
  · have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    have h2 : n ≠ 2 := by omega
    have h3 : n ≠ 3 := by omega
    have h4 : n ≠ 4 := by omega
    have h5 : n ≠ 5 := by omega
    have h6 : n ≠ 6 := by omega
    have h7 : n ≠ 7 := by omega
    have h8 : n ≠ 8 := by omega
    have h9 : n ≠ 9 := by omega
    have h10 : n ≠ 10 := by omega
    have h11 : n ≠ 11 := by omega
    have h12 : n ≠ 12 := by omega
    have h13 : n ≠ 13 := by omega
    have h14 : n ≠ 14 := by omega
    have h15 : n ≠ 15 := by omega
    have h16 : n ≠ 16 := by omega
    have h17 : n ≠ 17 := by omega
    have h18 : n ≠ 18 := by omega
    have h19 : n ≠ 19 := by omega
    have h20 : n ≠ 20 := by omega
    have h21 : n ≠ 21 := by omega
    have h22 : n ≠ 22 := by omega
    have h23 : n ≠ 23 := by omega
    have h24 : n ≠ 24 := by omega
    have h25 : n ≠ 25 := by omega
    have h26 : n ≠ 26 := by omega
    have h27 : n ≠ 27 := by omega
    have h28 : n ≠ 28 := by omega
    have h29 : n ≠ 29 := by omega
    have h30 : n ≠ 30 := by omega
    have h31 : n ≠ 31 := by omega
    have h32 : n ≠ 32 := by omega
    have h33 : n ≠ 33 := by omega
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, if_false, if_pos (show 8 ≤ n by omega), if_pos (show 4 ≤ n by omega)]
    rw [hrec n (by omega)]
    ring

private theorem reflectX (t : ℕ) (x y : ℤ) : cell 541 t (-x) y = cell 541 t x y := by
  induction t generalizing x y with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [show -x + 1 = -(x - 1) by omega, show -x - 1 = -(x + 1) by omega,
      ih x y, ih (x-1) y, ih (x+1) y, ih x (y+1), ih x (y-1)]
    ac_rfl


private theorem recurrence_late (hs : H1) (hm : H2) (n : ℕ) (hn : 38 ≤ n) :
    a n = 10001 * a (n-4) - 10000 * a (n-8) := by
  let digitWeight (t x : ℕ) : ℤ := if cell 541 t x 0 then 10 ^ x else 0

  let low (t width : ℕ) : ℤ := ∑ i ∈ Finset.range width, digitWeight t i

  have axisSum (n : ℕ) : a n = low n (n+1) := by
    change _ = ∑ k ∈ Finset.range (n+1), digitWeight n k
    rw [← Finset.sum_range_reflect]
    unfold a
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := by simp at hk; omega
    have heq : cell 541 n (↑k - ↑n) 0 = cell 541 n (↑(n - k)) 0 := by
      rw [show (k : ℤ) - n = -(↑(n - k) : ℤ) by omega, reflectX]
    simp only [digitWeight, show n+1-1-k=n-k by omega, heq]

  have low_period (hs : H1) {t w : ℕ} (ht : 30 ≤ t) (hw : w ≤ 14) :
      low (t+4) w = low t w := by
    apply Finset.sum_congr rfl
    intro x hx
    have h : x < 14 := by simp at hx; omega
    simp only [digitWeight, hs t x ht h]

  have shifted (hm : H2) (t : ℕ) (ht : 30 ≤ t) :
      a (t+4) = low (t+4) 14 + 10000 * (a t - low t 10) := by
    have hs (n : ℕ) : low t (n+10) = low t 10 +
        ∑ i ∈ Finset.range n, digitWeight t (10+i) := by
      rw [show low t (n+10) = ∑ j ∈ Finset.range (n+10), digitWeight t j from rfl, add_comm n 10, Finset.sum_range_add]
    have hs' (n : ℕ) : low (t+4) (n+14) = low (t+4) 14 +
        ∑ i ∈ Finset.range n, digitWeight (t+4) (14+i) := by
      rw [show low (t+4) (n+14) = ∑ j ∈ Finset.range (n+14), digitWeight (t+4) j from rfl, add_comm n 14, Finset.sum_range_add]
    rw [axisSum, axisSum, show t+4+1 = (t-9)+14 by omega, show t+1 = (t-9)+10 by omega,
      hs, hs', add_sub_cancel_left, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < t - 9 := Finset.mem_range.mp hi
    dsimp only [digitWeight]
    rw [show 14+i=10+i+4 by omega, hm t (10+i) ht (by omega) (by omega), pow_add]
    norm_num
    split <;> ring
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = t+8 := ⟨n-8, by omega⟩
  -- The same correction term occurs on both four-step transitions.
  have h1 := shifted hm t (by omega)
  have h2 := shifted hm (t+4) (by omega)
  rw [low_period hs (by omega : 30 ≤ t+4) (by decide : 14 ≤ 14),
    low_period hs (by omega : 30 ≤ t) (by decide : 10 ≤ 14)] at h2
  rw [show t+8=t+4+4 by omega, show t+4+4-4=t+4 by omega, show t+4+4-8=t by omega]
  linarith



set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
private theorem finiteData :
    (∀ n : ℕ, n < 34 → (a n : ℚ) = ([
  1,
  10,
  100,
  1001,
  10010,
  100100,
  1001011,
  10010001,
  100101100,
  1001000011,
  10010111101,
  100100011110,
  1001011000100,
  10010000111001,
  100101111010010,
  1001000111100100,
  10010110001010011,
  100100001110101001,
  1001011110100000100,
  10010001111001111011,
  100101100010100010001,
  1001000011101011100100,
  10010111101000001010011,
  100100011110011100100001,
  1001011000101000001001100,
  10010000111010111100110011,
  100101111010000011011001101,
  1001000111100111000100110010,
  10010110001010000011011001100,
  100100001110101111100100110011,
  1001011110100000111011011001101,
  10010001111001110010100100110010,
  100101100010100000101011011001100,
  1001000011101011111000100100110011
] : List ℚ).getD n 0) ∧
    (∀ n : ℕ, 34 ≤ n → n < 38 → a n = 10001 * a (n-4) - 10000 * a (n-8)) := by
  let initialValues : Array ℤ := #[1, 10, 100, 1001,
  10010, 100100, 1001011, 10010001,
  100101100, 1001000011, 10010111101, 100100011110,
  1001011000100, 10010000111001, 100101111010010, 1001000111100100,
  10010110001010011, 100100001110101001, 1001011110100000100, 10010001111001111011,
  100101100010100010001, 1001000011101011100100, 10010111101000001010011, 100100011110011100100001,
  1001011000101000001001100, 10010000111010111100110011, 100101111010000011011001101, 1001000111100111000100110010,
  10010110001010000011011001100, 100100001110101111100100110011, 1001011110100000111011011001101, 10010001111001110010100100110010,
  100101100010100000101011011001100, 1001000011101011111000100100110011, 10010111101000001110111011011001101, 100100011110011100101010100100110010,
  1001011000101000001010101011011001100, 10010000111010111110001000100100110011]
  let rule (c r l u d : Bool) : Bool :=
    (541 : ℕ).testBit (c.toNat + 2 * (r.toNat + l.toNat + u.toNat + d.toNat))

  have reflectY (t : ℕ) (x y : ℤ) : cell 541 t x (-y) = cell 541 t x y := by
    induction t generalizing x y with
    | zero => simp [cell]
    | succ t ih =>
      simp only [cell]
      rw [show -y + 1 = -(y - 1) by omega, show -y - 1 = -(y + 1) by omega,
        ih x y, ih (x+1) y, ih (x-1) y, ih x (y-1), ih x (y+1)]
      ac_rfl

  let inward (n : Nat) : Nat :=
    match n with
    | 0 => 1
    | n + 1 => n

  have inwardX (t x y : ℕ) :
      cell 541 t ((x : ℤ) - 1) y = cell 541 t (inward x : ℕ) y := by
    cases x with
    | zero => simpa [inward] using reflectX t 1 y
    | succ x => simp [inward]

  have inwardY (t x y : ℕ) :
      cell 541 t x ((y : ℤ) - 1) = cell 541 t x (inward y : ℕ) := by
    cases y with
    | zero => simpa [inward] using reflectY t x 1
    | succ y => simp [inward]

  have quadrantStep (t x y : ℕ) :
      cell 541 (t + 1) x y =
      rule (cell 541 t x y) (cell 541 t (x+1 : ℕ) y)
        (cell 541 t (inward x : ℕ) y) (cell 541 t x (y+1 : ℕ))
        (cell 541 t x (inward y : ℕ)) := by
    simp [cell, rule, inwardX, inwardY]

  have outside (t x y : ℕ) (h : t < x + y) : cell 541 t x y = (t != 0) := by
    induction t generalizing x y with
    | zero =>
      have hxy : ¬ (x = 0 ∧ y = 0) := by omega
      simp [cell, hxy]
    | succ t ih =>
      rw [quadrantStep, ih x y (by omega), ih (x+1) y (by omega),
        ih (inward x) y (by cases x <;> simp [inward] at * <;> omega),
        ih x (y+1) (by omega),
        ih x (inward y) (by cases y <;> simp [inward] at * <;> omega)]
      cases t <;> first | decide | (simp [rule]; decide)

  -- Each bit position computes one application of Rule 541.
  let bitRule (m c r l u d : ℕ) : ℕ :=
    let p := r ^^^ l
    let q := u ^^^ d
    let odd := p ^^^ q
    let second := (r &&& l) ^^^ (u &&& d) ^^^ (p &&& q)
    let four := r &&& l &&& u &&& d
    ((m ^^^ c) &&& (m ^^^ odd) &&& (m ^^^ four)) |||
      (odd &&& (m ^^^ second)) ||| (four &&& c)

  have bitRule_spec (m c r l u d i : ℕ) (hm : m.testBit i = true) :
      (bitRule m c r l u d).testBit i =
        rule (c.testBit i) (r.testBit i) (l.testBit i) (u.testBit i) (d.testBit i) := by
    simp only [bitRule, Nat.testBit_lor, Nat.testBit_land, Nat.testBit_xor, hm]
    cases c.testBit i <;> cases r.testBit i <;> cases l.testBit i <;>
      cases u.testBit i <;> cases d.testBit i <;> decide

  let mask (n : ℕ) : ℕ := 2^n - 1

  let packedRow (rows : Array ℕ) (t y : ℕ) : ℕ :=
    let raw := if y ≤ t then (rows[y]?.getD 0) &&& mask (t+1) else 0
    if t = 0 then raw else raw ||| (if y ≤ t then mask (t+3) ^^^ mask (t+1) else mask (t+3))

  let packedValue (rows : Array ℕ) (t x y : ℕ) : Bool :=
    if x ≤ t ∧ y ≤ t then (rows[y]?.getD 0).testBit x else t != 0

  have packedRow_spec (rows : Array ℕ) (t x y : ℕ) (hx : x < t+3) :
      (packedRow rows t y).testBit x = packedValue rows t x y := by
    have hi : (x < t+1) ↔ x ≤ t := by omega
    unfold packedRow packedValue
    dsimp only
    split_ifs <;>
      try simp only [mask, Nat.testBit_lor, Nat.testBit_land, Nat.testBit_xor,
        Nat.testBit_two_pow_sub_one, hx, hi] <;>
      try simp_all
    all_goals
      first
      | omega
      | have hz : t = 0 := by assumption
        simp [hz]
      | have hxt : ¬x ≤ t := by omega
        simp [hxt, show t ≠ 0 by assumption]

  let fromLeft (c : ℕ) : ℕ := (c <<< 1) ||| ((c >>> 1) &&& 1)

  have fromLeft_spec (c x : ℕ) : (fromLeft c).testBit x = c.testBit (inward x) := by
    have hOne : (1 : ℕ).testBit x = decide (x < 1) := by
      exact Nat.testBit_two_pow_sub_one 1 x
    simp only [fromLeft, Nat.testBit_lor, Nat.testBit_land, Nat.testBit_shiftLeft,
      Nat.testBit_shiftRight, hOne]
    cases x with
    | zero => simp [inward]
    | succ x => simp [inward, show 1 ≤ x + 1 by omega]

  let packedStep (t : ℕ) (rows : Array ℕ) : Array ℕ :=
    Array.ofFn fun y : Fin (t+2) =>
      let c := packedRow rows t y
      mask (t+2) &&& bitRule (mask (t+2)) c (c >>> 1) (fromLeft c)
        (packedRow rows t (y+1)) (packedRow rows t (inward y))

  let packedGrid : ℕ → Array ℕ :=
    fun t => Nat.rec #[1] packedStep t

  have packedGrid_zero : packedGrid 0 = #[1] := rfl

  have packedGrid_succ (t : ℕ) : packedGrid (t+1) = packedStep t (packedGrid t) := rfl

  have packedGrid_size (t : ℕ) : (packedGrid t).size = t+1 := by
    cases t <;> simp [packedGrid_zero, packedGrid_succ, packedStep]

  have packed_sound (t x y : ℕ) : packedValue (packedGrid t) t x y = cell 541 t x y := by
    induction t generalizing x y with
    | zero => cases x <;> cases y <;> simp [packedValue, packedGrid_zero, cell] <;> omega
    | succ t ih =>
      by_cases hxy : x ≤ t+1 ∧ y ≤ t+1
      · obtain ⟨hx, hy⟩ := hxy
        have hstep :
            packedValue (packedGrid (t+1)) (t+1) x y =
            (bitRule (mask (t+2)) (packedRow (packedGrid t) t y) (packedRow (packedGrid t) t y >>> 1)
               (fromLeft (packedRow (packedGrid t) t y))
               (packedRow (packedGrid t) t (y+1)) (packedRow (packedGrid t) t (inward y))).testBit x := by
          suffices h :
              (mask (t+2) &&& bitRule (mask (t+2)) (packedRow (packedGrid t) t y)
                (packedRow (packedGrid t) t y >>> 1) (fromLeft (packedRow (packedGrid t) t y))
                (packedRow (packedGrid t) t (y+1)) (packedRow (packedGrid t) t (inward y))).testBit x =
              (bitRule (mask (t+2)) (packedRow (packedGrid t) t y) (packedRow (packedGrid t) t y >>> 1)
                (fromLeft (packedRow (packedGrid t) t y))
                (packedRow (packedGrid t) t (y+1)) (packedRow (packedGrid t) t (inward y))).testBit x by
              simpa only [packedValue, if_pos (show x ≤ t+1 ∧ y ≤ t+1 from ⟨hx, hy⟩), packedGrid_succ, packedStep, Array.getElem?_ofFn,
                show y < t+2 by omega, dif_pos, Option.getD_some] using h
          simp only [Nat.testBit_land, mask, Nat.testBit_two_pow_sub_one, show x < t+2 by omega,
            decide_true, Bool.true_and]
        rw [hstep, bitRule_spec _ _ _ _ _ _ _ (by simp [mask, show x < t+2 by omega]),
          Nat.testBit_shiftRight, fromLeft_spec, show 1 + x = x+1 by omega]
        rw [packedRow_spec _ _ _ _ (by omega),
          packedRow_spec _ _ _ _ (by omega),
          packedRow_spec _ _ _ _ (by cases x <;> simp [inward] at * <;> omega),
          packedRow_spec _ _ _ _ (by omega),
          packedRow_spec _ _ _ _ (by omega)]
        simpa only [ih] using (quadrantStep t x y).symm
      · have hout : t+1 < x+y := by omega
        simp only [packedValue, hxy, if_false, outside (t+1) x y hout]

  let seqPacked (n : ℕ) : ℤ :=
    let g := packedGrid n
    ∑ k ∈ Finset.range (n+1), if packedValue g n (n-k) 0 then (10 : ℤ)^(n-k) else 0

  -- The kernel checks the transition between every pair of listed layers.
  let certificate : Array (Array ℕ) := #[
    #[1],
    #[2, 3],
    #[4, 6, 7],
    #[9, 12, 14, 15],
    #[18, 27, 28, 30, 31],
    #[36, 48, 57, 60, 62, 63],
    #[75, 111, 118, 123, 124, 126, 127],
    #[145, 194, 224, 240, 249, 252, 254, 255],
    #[300, 444, 479, 495, 502, 507, 508, 510, 511],
    #[579, 779, 908, 966, 992, 1008, 1017, 1020, 1022, 1023],
    #[1213, 1784, 1905, 1979, 2015, 2031, 2038, 2043, 2044, 2046, 2047],
    #[2334, 3127, 3623, 3857, 3979, 4038, 4064, 4080, 4089, 4092, 4094, 4095],
    #[4804, 7106, 7657, 7916, 8048, 8124, 8159, 8175, 8182, 8187, 8188, 8190, 8191],
    #[9273, 12476, 14558, 15431, 15911, 16147, 16268, 16326, 16352, 16368, 16377, 16380, 16382, 16383],
    #[19410, 28571, 30468, 31738, 32219, 32488, 32633, 32699, 32735, 32751, 32758, 32763, 32764, 32766, 32767],
    #[37348, 50024, 57969, 61698, 63620, 64583, 65063, 65297, 65419, 65478, 65504, 65520, 65529, 65532, 65534, 65535],
    #[76883, 113671, 122526, 126716, 128893, 129976, 130521, 130796, 130928, 131004, 131039, 131055, 131062, 131067, 131068, 131070, 131071],
    #[148393, 199674, 232932, 246811, 254522, 258327, 260230, 261191, 261671, 261907, 262028, 262086, 262112, 262128, 262137, 262140, 262142, 262143],
    #[310532, 457120, 487425, 507840, 515568, 519922, 522104, 523194, 523739, 524008, 524153, 524219, 524255, 524271, 524278, 524283, 524284, 524286, 524287],
    #[597627, 800479, 927742, 987199, 1018063, 1033325, 1040951, 1044758, 1046660, 1047623, 1048103, 1048337, 1048459, 1048518, 1048544, 1048560, 1048569, 1048572, 1048574, 1048575],
    #[1230097, 1818634, 1959964, 2027406, 2062229, 2079616, 2088384, 2092792, 2094969, 2096056, 2096601, 2096876, 2097008, 2097084, 2097119, 2097135, 2097142, 2097147, 2097148, 2097150, 2097151],
    #[2374372, 3194856, 3727353, 3948646, 4072292, 4133247, 4163775, 4179015, 4186678, 4190487, 4192390, 4193351, 4193831, 4194067, 4194188, 4194246, 4194272, 4194288, 4194297, 4194300, 4194302, 4194303],
    #[4968531, 7314127, 7798886, 8126362, 8248985, 8318756, 8353543, 8371098, 8379880, 8384250, 8386424, 8387514, 8388059, 8388328, 8388473, 8388539, 8388575, 8388591, 8388598, 8388603, 8388604, 8388606, 8388607],
    #[9561889, 12807610, 14843696, 15794274, 16288998, 16533215, 16655096, 16716146, 16746631, 16761957, 16769591, 16773398, 16775300, 16776263, 16776743, 16776977, 16777099, 16777158, 16777184, 16777200, 16777209, 16777212, 16777214, 16777215],
    #[19681356, 29098188, 31359183, 32440223, 32996184, 33274112, 33414743, 33484302, 33519416, 33536984, 33545672, 33550072, 33552249, 33553336, 33553881, 33554156, 33554288, 33554364, 33554399, 33554415, 33554422, 33554427, 33554428, 33554430, 33554431],
    #[37990195, 51117875, 59637556, 63176744, 65155111, 66131455, 66619808, 66864608, 66986727, 67047687, 67078311, 67093575, 67101238, 67105047, 67106950, 67107911, 67108391, 67108627, 67108748, 67108806, 67108832, 67108848, 67108857, 67108860, 67108862, 67108863],
    #[79496909, 117026508, 124780739, 130023363, 131985360, 133100064, 133657119, 133937311, 134077464, 134147707, 134182683, 134200218, 134209000, 134213370, 134215544, 134216634, 134217179, 134217448, 134217593, 134217659, 134217695, 134217711, 134217718, 134217723, 134217724, 134217726, 134217727],
    #[152990002, 204921139, 237502268, 252707004, 260620815, 264531407, 266481632, 267458408, 267946983, 268191188, 268313316, 268374374, 268404871, 268420197, 268427831, 268431638, 268433540, 268434503, 268434983, 268435217, 268435339, 268435398, 268435424, 268435440, 268435449, 268435452, 268435454, 268435455],
    #[314902220, 465569484, 501743827, 519044939, 527941108, 532385840, 534635871, 535749143, 536310104, 536590475, 536730715, 536800792, 536835896, 536853464, 536862152, 536866552, 536868729, 536869816, 536870361, 536870636, 536870768, 536870844, 536870879, 536870895, 536870902, 536870907, 536870908, 536870910, 536870911],
    #[607844659, 817887539, 954203940, 1010827296, 1042485251, 1058103183, 1065916544, 1069833440, 1071787559, 1072764708, 1073253284, 1073497575, 1073619703, 1073680647, 1073711271, 1073726535, 1073734198, 1073738007, 1073739910, 1073740871, 1073741351, 1073741587, 1073741708, 1073741766, 1073741792, 1073741808, 1073741817, 1073741820, 1073741822, 1073741823],
    #[1271953101, 1872426700, 1996488923, 2080374783, 2111766524, 2129600632, 2138514303, 2142997279, 2145240536, 2146362075, 2146922779, 2147203224, 2147343387, 2147413627, 2147448603, 2147466138, 2147474920, 2147479290, 2147481464, 2147482554, 2147483099, 2147483368, 2147483513, 2147483579, 2147483615, 2147483631, 2147483638, 2147483643, 2147483644, 2147483646, 2147483647],
    #[2447845682, 3278735667, 3800039168, 4043309272, 4169932923, 4232503219, 4263705752, 4279333096, 4287150119, 4291058724, 4293013092, 4293990247, 4294478820, 4294723029, 4294845156, 4294906214, 4294936711, 4294952037, 4294959671, 4294963478, 4294965380, 4294966343, 4294966823, 4294967057, 4294967179, 4294967238, 4294967264, 4294967280, 4294967289, 4294967292, 4294967294, 4294967295],
    #[5038429900, 7449114316, 8027898111, 8304721799, 8447057684, 8518172676, 8554173255, 8571987727, 8580962264, 8585448411, 8587691419, 8588812824, 8589373787, 8589654154, 8589794395, 8589864472, 8589899576, 8589917144, 8589925832, 8589930232, 8589932409, 8589933496, 8589934041, 8589934316, 8589934448, 8589934524, 8589934559, 8589934575, 8589934582, 8589934587, 8589934588, 8589934590, 8589934591],
    #[9725511987, 13086198067, 15267266308, 16173236344, 16679764203, 16929652731, 17054665912, 17117334256, 17148601127, 17164235172, 17172052068, 17175960807, 17177914916, 17178892068, 17179380644, 17179624935, 17179747063, 17179808007, 17179838631, 17179853895, 17179861558, 17179865367, 17179867270, 17179868231, 17179868711, 17179868947, 17179869068, 17179869126, 17179869152, 17179869168, 17179869177, 17179869180, 17179869182, 17179869183],
    #[20351252173, 29958829772, 31943819515, 33285996423, 33788264260, 34073608356, 34216227095, 34287958575, 34323848280, 34341793435, 34350765851, 34355252120, 34357495259, 34358616795, 34359177499, 34359457944, 34359598107, 34359668347, 34359703323, 34359720858, 34359729640, 34359734010, 34359736184, 34359737274, 34359737819, 34359738088, 34359738233, 34359738299, 34359738335, 34359738351, 34359738358, 34359738363, 34359738364, 34359738366, 34359738367],
    #[39165536562, 52459768115, 60800630528, 64692944952, 66718924859, 67720052251, 68219293376, 68469330368, 68594403719, 68656940132, 68688208484, 68703842663, 68711659684, 68715568165, 68717522532, 68718499687, 68718988260, 68719232469, 68719354596, 68719415654, 68719446151, 68719461477, 68719469111, 68719472918, 68719474820, 68719475783, 68719476263, 68719476497, 68719476619, 68719476678, 68719476704, 68719476720, 68719476729, 68719476732, 68719476734, 68719476735],
    #[80614872780, 119185831628, 128446365951, 132875550663, 135152926676, 136290763236, 136866766911, 137151801023, 137295394360, 137367174043, 137403063707, 137421008408, 137429980955, 137434467290, 137436710299, 137437831704, 137438392667, 137438673034, 137438813275, 137438883352, 137438918456, 137438936024, 137438944712, 137438949112, 137438951289, 137438952376, 137438952921, 137438953196, 137438953328, 137438953404, 137438953439, 137438953455, 137438953462, 137438953467, 137438953468, 137438953470, 137438953471],
    #[155608189235, 209379166515, 244276264772, 258771779768, 266876223883, 270874443275, 272874667972, 273877342552, 274377613783, 274627760228, 274752833636, 274815370471, 274846638820, 274862272868, 274870089828, 274873998567, 274875952676, 274876929828, 274877418404, 274877662695, 274877784823, 274877845767, 274877876391, 274877891655, 274877899318, 274877903127, 274877905030, 274877905991, 274877906471, 274877906707, 274877906828, 274877906886, 274877906912, 274877906928, 274877906937, 274877906940, 274877906942, 274877906943]
  ]


  let layer (t : ℕ) : Array ℕ := certificate[t]?.getD #[]

  have certificate_step (t : ℕ) (ht : t < 37) :
      packedStep t (layer t) = layer (t+1) := by
    interval_cases t <;> (try simp (config := { zetaDelta := true }) only; decide)

  have grid_eq_layer (t : ℕ) (ht : t < 38) : packedGrid t = layer t := by
    induction t with
    | zero =>
      simp (config := { zetaDelta := true }) only
      decide
    | succ t ih =>
      rw [packedGrid_succ, ih (by omega), certificate_step t (by omega)]

  have seqPacked_eval (t : ℕ) (ht : t < 38) :
      seqPacked t =
        (∑ k ∈ Finset.range (t+1), if packedValue (layer t) t (t-k) 0 then (10 : ℤ)^(t-k) else 0) := by
    dsimp only [seqPacked]
    rw [grid_eq_layer t ht]


  have sequence_sound (n : ℕ) : seqPacked n = a n := by
    simp only [seqPacked, a]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := by simp at hk; omega
    have heq : cell 541 n (↑k - ↑n) 0 = cell 541 n (↑(n-k)) 0 := by
      rw [show (k : ℤ) - n = -(↑(n-k) : ℤ) by omega, reflectX]
    simp only [packed_sound, Nat.cast_zero, heq]
  have evalInitial (n : ℕ) (hn : n < 38) : a n = initialValues[n]?.getD 0 := by
    rw [← sequence_sound, seqPacked_eval n hn]
    interval_cases n <;> (try simp (config := { zetaDelta := true }) only; decide)
  constructor
  · intro n hn
    rw [evalInitial n (by omega)]
    interval_cases n <;> norm_num [initialValues]
  · intro n hn hn'
    rw [evalInitial n hn', evalInitial (n-4) (by omega), evalInitial (n-8) (by omega)]
    interval_cases n <;> (try simp (config := { zetaDelta := true }) only; decide)

end

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282984.main := by
  intro fixed travelling
  have recInt (n : ℕ) (hn : 34 ≤ n) :
      a n = 10001 * a (n-4) - 10000 * a (n-8) := by
    by_cases h : 38 ≤ n
    · exact recurrence_late fixed travelling n h
    · exact finiteData.2 n hn (by omega)
  have recRat (n : ℕ) (hn : 34 ≤ n) :
      (a n : ℚ) = 10001 * a (n-4) - 10000 * a (n-8) := by
    exact_mod_cast recInt n hn
  exact ⟨recRat, rule541_generatingFunction _ finiteData.1 recRat⟩


end OMA.R_oeis_a282984_R1
