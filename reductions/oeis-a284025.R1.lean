import OMAStatements.S_oeis_a284025

-- Reduction oeis-a284025.R1 of the axis recurrence and generating function for Rule 782.
-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a284025_R1

open OMA.S_oeis_a284025 Finset PowerSeries

private theorem reflectY (t : ℕ) (x y : ℤ) :
    cell 782 t x (-y) = cell 782 t x y := by
  induction t generalizing x y with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell, show -y + 1 = -(y - 1) by ring,
      show -y - 1 = -(y + 1) by ring, ih]
    congr 1
    ring

private theorem swapCoordinates (t : ℕ) (x y : ℤ) :
    cell 782 t y x = cell 782 t x y := by
  induction t generalizing x y with
  | zero => simp [cell, and_comm]
  | succ t ih =>
    simp only [cell, ih y x, ih y (x + 1), ih y (x - 1),
      ih (y + 1) x, ih (y - 1) x]
    congr 1
    ring

private theorem axisNext (t : ℕ) (x : ℤ) :
    cell 782 (t + 1) x 0 =
      (782 : ℕ).testBit ((cell 782 t x 0).toNat +
        2 * ((cell 782 t (x + 1) 0).toNat + (cell 782 t (x - 1) 0).toNat +
          (cell 782 t x 1).toNat + (cell 782 t x 1).toNat)) := by
  simp only [cell, zero_add, zero_sub, reflectY]

private theorem originOn (t : ℕ) : cell 782 t 0 0 = true := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [axisNext, ih, zero_add, zero_sub, swapCoordinates t 0 (-1),
      reflectY, swapCoordinates t 1 0]
    cases h : cell 782 t 1 0 <;> decide

private theorem adjacentNext (t : ℕ) (hzero : cell 782 t 2 0 = false) :
    cell 782 (t + 1) 1 0 = !(cell 782 t 1 1) := by
  rw [axisNext, show (1 : ℤ) + 1 = 2 by decide, sub_self, hzero, originOn]
  cases hc : cell 782 t 1 0 <;> cases hd : cell 782 t 1 1 <;> decide

private theorem diagonalNext (t : ℕ) (hsupport : cell 782 t 2 1 = true) :
    cell 782 (t + 1) 1 1 = cell 782 t 1 0 := by
  simp only [cell]
  rw [show (1 : ℤ) + 1 = 2 by decide, sub_self,
    swapCoordinates t 2 1, swapCoordinates t 1 0, hsupport]
  cases hc : cell 782 t 1 0 <;> cases hd : cell 782 t 1 1 <;> decide

private theorem firstGapNext (t : ℕ) (hsupport : cell 782 t 2 1 = true)
    (hzero : cell 782 t 2 0 = false) (hthree : cell 782 t 3 0 = false) :
    cell 782 (t + 1) 2 0 = false := by
  rw [axisNext, show (2 : ℤ) + 1 = 3 by decide,
    show (2 : ℤ) - 1 = 1 by decide, hzero, hthree, hsupport]
  cases hc : cell 782 t 1 0 <;> decide

private theorem gapNext (t : ℕ) (x : ℤ) (hc : cell 782 t x 0 = false)
    (hr : cell 782 t (x + 1) 0 = false) (hl : cell 782 t (x - 1) 0 = false) :
    cell 782 (t + 1) x 0 = false := by
  rw [axisNext, hc, hr, hl]
  cases h : cell 782 t x 1 <;> decide

private theorem coreAndGapFromSupport
    (support : ∀ n : ℕ, 22 ≤ n → cell 782 n 2 1 = true)
    (tipZeros : ∀ n : ℕ, 22 ≤ n →
      cell 782 n ((n - 14 : ℕ) : ℤ) 0 = false ∧
      cell 782 n ((n - 15 : ℕ) : ℤ) 0 = false)
    (initialAdjacent : cell 782 22 1 0 = true)
    (initialDiagonal : cell 782 22 1 1 = true)
    (initialGap : ∀ k : ℕ, 2 ≤ k → k + 14 ≤ 22 → cell 782 22 (k : ℤ) 0 = false)
    (n : ℕ) (hn : 22 ≤ n) :
    (cell 782 n 0 0 = true ∧ cell 782 n 1 0 = decide (n % 4 = 1 ∨ n % 4 = 2)) ∧
      ∀ k : ℕ, 2 ≤ k → k + 14 ≤ n → cell 782 n (k : ℤ) 0 = false := by
  have state :
      (cell 782 n 1 0 = decide (n % 4 = 1 ∨ n % 4 = 2)) ∧
      (cell 782 n 1 1 = decide (n % 4 = 2 ∨ n % 4 = 3)) ∧
      ∀ k : ℕ, 2 ≤ k → k + 14 ≤ n → cell 782 n (k : ℤ) 0 = false := by
    induction n, hn using Nat.le_induction with
    | base =>
      exact ⟨initialAdjacent, initialDiagonal, initialGap⟩
    | succ t ht ih =>
      obtain ⟨hAdj, hDiag, hGap⟩ := ih
      have hsupport := support t ht
      have h2 := hGap 2 (by decide) (by omega)
      have h3 := hGap 3 (by decide) (by omega)
      have hphase : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
      refine ⟨?_, ?_, ?_⟩
      · rw [adjacentNext t h2, hDiag]
        rcases hphase with h | h | h | h <;> simp [Nat.add_mod, h]
      · rw [diagonalNext t hsupport, hAdj]
        rcases hphase with h | h | h | h <;> simp [Nat.add_mod, h]
      · intro k hk hkt
        by_cases hfirst : k = 2
        · subst k
          exact firstGapNext t hsupport h2 h3
        by_cases hinterior : k + 15 ≤ t
        · apply gapNext t (k : ℤ) (hGap k hk (by omega))
          · have hp : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by omega
            rw [hp]
            exact hGap (k + 1) (by omega) (by omega)
          · have hm : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
            rw [hm]
            exact hGap (k - 1) (by omega) (by omega)
        · obtain ⟨h14, h15⟩ := tipZeros (t + 1) (by omega)
          have he : k = t + 1 - 14 ∨ k = t + 1 - 15 := by omega
          rcases he with rfl | rfl
          · exact h14
          · exact h15
  exact ⟨⟨originOn n, state.1⟩, state.2.2⟩

private theorem axis_decomposition
    (core : ∀ n : ℕ, 22 ≤ n → cell 782 n 0 0 = true ∧
      cell 782 n 1 0 = decide (n % 4 = 1 ∨ n % 4 = 2))
    (middle : ∀ n : ℕ, 22 ≤ n → ∀ k : ℕ, 2 ≤ k → k + 14 ≤ n →
      cell 782 n (k : ℤ) 0 = false)
    (n : ℕ) (hn : 22 ≤ n) :
    a n = (10 : ℤ) ^ n + (if n % 4 = 1 ∨ n % 4 = 2 then 10 ^ (n - 1) else 0) +
      ∑ d ∈ range 14, if cell 782 n ((n - d : ℕ) : ℤ) 0 then (10 : ℤ) ^ d else 0 := by
  let digit (k : ℕ) : ℤ := if cell 782 n (k : ℤ) 0 then 10 ^ (n - k) else 0
  let tipDigit (d : ℕ) : ℤ := if cell 782 n ((n - d : ℕ) : ℤ) 0 then 10 ^ d else 0
  obtain ⟨origin, adjacent⟩ := core n hn
  have origin_digit : digit 0 = 10 ^ n := by simp [digit, origin]
  have adjacent_digit : digit 1 =
      (if n % 4 = 1 ∨ n % 4 = 2 then 10 ^ (n - 1) else 0) := by
    by_cases h : n % 4 = 1 ∨ n % 4 = 2 <;> simp [digit, adjacent, h]
  have prefix_sum : (∑ k ∈ range (n - 13), digit k) = digit 0 + digit 1 := by
    have split : n - 13 = 2 + (n - 15) := by omega
    rw [split, sum_range_add]
    have zeros : (∑ k ∈ range (n - 15), digit (2 + k)) = 0 := by
      apply sum_eq_zero
      intro k hk
      have hk' := mem_range.mp hk
      simp only [digit, middle n hn (2 + k) (by omega) (by omega), Bool.false_eq_true, if_false]
    rw [zeros, add_zero]
    simp [sum_range_succ]
  have tip : (∑ k ∈ range 14, digit (n - 13 + k)) = ∑ d ∈ range 14, tipDigit d := by
    calc
      (∑ k ∈ range 14, digit (n - 13 + k)) =
          ∑ k ∈ range 14, tipDigit (14 - 1 - k) := by
        apply sum_congr rfl
        intro k hk
        have hk' := mem_range.mp hk
        have position : n - (14 - 1 - k) = n - 13 + k := by omega
        have depth : n - (n - 13 + k) = 14 - 1 - k := by omega
        simp only [digit, tipDigit, position, depth]
      _ = _ := sum_range_reflect _ _
  have split : n + 1 = (n - 13) + 14 := by omega
  change (∑ k ∈ range (n + 1), digit k) = _ + _ + (∑ d ∈ range 14, tipDigit d)
  rw [split, sum_range_add, prefix_sum, tip, origin_digit, adjacent_digit]

private theorem recurrence_from_profile (b : ℕ → ℤ)
    (hprofile : ∀ n : ℕ, 22 ≤ n →
      a n = 10 ^ n + (if n % 4 = 1 ∨ n % 4 = 2 then 10 ^ (n - 1) else 0) + b n)
    (hperiod : ∀ n : ℕ, 22 ≤ n → b (n + 8) = b n) :
    ∀ n : ℕ, 33 ≤ n → (a n : ℚ) =
      10 * a (n - 1) - 100 * a (n - 2) + 1000 * a (n - 3) +
        a (n - 8) - 10 * a (n - 9) + 100 * a (n - 10) - 1000 * a (n - 11) := by
  intro n hn
  let t := n - 12
  have ht : 21 ≤ t := by dsimp [t]; omega
  have hform (i : ℕ) (hi : 1 ≤ i) :
      (a (t + i) : ℚ) = (10 : ℚ) ^ t *
        ((10 : ℚ)^i + (if (t % 4 + i) % 4 = 1 ∨ (t % 4 + i) % 4 = 2
           then (10 : ℚ)^(i - 1) else 0)) + (b (t + i) : ℚ) := by
    rw [hprofile (t + i) (by omega)]
    have hm : (t + i) % 4 = (t % 4 + i) % 4 := by omega
    rw [hm, show t + i - 1 = t + (i - 1) by omega]
    split <;> push_cast <;> simp only [pow_add] <;> ring
  have hb12 : b (t + 12) = b (t + 4) := hperiod (t + 4) (by omega)
  have hb11 : b (t + 11) = b (t + 3) := hperiod (t + 3) (by omega)
  have hb10 : b (t + 10) = b (t + 2) := hperiod (t + 2) (by omega)
  have hb9 : b (t + 9) = b (t + 1) := hperiod (t + 1) (by omega)
  have hcalc : (a (t + 12) : ℚ) =
      10 * a (t + 11) - 100 * a (t + 10) + 1000 * a (t + 9) +
        a (t + 4) - 10 * a (t + 3) + 100 * a (t + 2) - 1000 * a (t + 1) := by
    rw [hform 12 (by decide), hform 11 (by decide), hform 10 (by decide), hform 9 (by decide),
      hform 4 (by decide), hform 3 (by decide), hform 2 (by decide), hform 1 (by decide),
      hb12, hb11, hb10, hb9]
    have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
    rcases hmod with h | h | h | h <;> norm_num [h] <;> ring
  simpa only [show n = t + 12 by dsimp [t]; omega,
    show t + 12 - 1 = t + 11 by omega, show t + 12 - 2 = t + 10 by omega,
    show t + 12 - 3 = t + 9 by omega, show t + 12 - 8 = t + 4 by omega,
    show t + 12 - 9 = t + 3 by omega, show t + 12 - 10 = t + 2 by omega,
    show t + 12 - 11 = t + 1 by omega] using hcalc

/-- The recurrence determines the coefficients above degree 32, leaving only the initial
coefficients to verify in the proposed generating function. -/
private theorem rule782_generating_function
    (hrec : ∀ n : ℕ, 33 ≤ n → (a n : ℚ) =
      10 * a (n - 1) - 100 * a (n - 2) + 1000 * a (n - 3) + a (n - 8) -
      10 * a (n - 9) + 100 * a (n - 10) - 1000 * a (n - 11)) :
    let denominator : PowerSeries ℚ :=
      (X - 1) * (X + 1) * (10 * X - 1) * (X ^ 2 + 1) * (100 * X ^ 2 + 1) * (X ^ 4 + 1)
    let numerator : PowerSeries ℚ :=
      100000000000000000000 * X ^ 32 + 101000000000000000000 * X ^ 30 + 1000000000000000000 * X ^ 28 +
      1010000000000000000 * X ^ 27 - 10000000000000000 * X ^ 26 - 9900000000000000 * X ^ 25 -
      100010001000000000000 * X ^ 24 - 101000000000000 * X ^ 23 - 101000099010000000000 * X ^ 22 -
      1010000000000 * X ^ 21 - 999999010000000000 * X ^ 20 - 1010000000000000000 * X ^ 19 +
      9999999900000000 * X ^ 18 + 9899990100000000 * X ^ 17 + 999900000000 * X ^ 16 +
      100990000000000 * X ^ 15 - 990100000000 * X ^ 14 - 100000000 * X ^ 13 -
      100000000 * X ^ 12 - 9999010000 * X ^ 11 - 1000000 * X ^ 10 - 99999900 * X ^ 9 +
      1000000 * X ^ 8 + 990001 * X ^ 7 + 101 * X ^ 6 + 101 * X ^ 5 + X ^ 4 + X ^ 3 +
      101 * X ^ 2 + X + 1
    (∀ n : ℕ, n ≤ 32 → coeff n (mk (fun j => (a j : ℚ)) * denominator) = coeff n numerator) →
      mk (fun j => (a j : ℚ)) * denominator = numerator := by
  dsimp only
  intro hsmall
  ext n
  by_cases h : n ≤ 32
  · exact hsmall n h
  have hn : 33 ≤ n := by omega
  have hden : ((X - 1) * (X + 1) * (10 * X - 1) * (X ^ 2 + 1) *
        (100 * X ^ 2 + 1) * (X ^ 4 + 1) : PowerSeries ℚ) =
      1 - C (10 : ℚ) * X ^ 1 + C (100 : ℚ) * X ^ 2 - C (1000 : ℚ) * X ^ 3 - X ^ 8 +
        C (10 : ℚ) * X ^ 9 - C (100 : ℚ) * X ^ 10 + C (1000 : ℚ) * X ^ 11 := by
    simp only [map_ofNat]
    ring
  rw [hden]
  conv_rhs => simp only [← map_ofNat (C : ℚ →+* PowerSeries ℚ)]
  simp (disch := omega) only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub,
    coeff_mul_X_pow', coeff_mul_C, coeff_mk, coeff_C, coeff_X_pow, coeff_X,
    coeff_one, if_pos, if_neg, add_zero, sub_zero]
  linear_combination hrec n hn

/-- The off-axis support cell next to the origin stays on. -/
def H1 : Prop :=
  ∀ n : ℕ, 22 ≤ n → cell 782 n 2 1 = true

/-- In moving coordinates, the 14 tip digits have period 8. The next two
depths stay off and supply the far boundary of the axis gap. -/
def H2 : Prop :=
  (∀ n : ℕ, 22 ≤ n →
    cell 782 n ((n - 14 : ℕ) : ℤ) 0 = false ∧
    cell 782 n ((n - 15 : ℕ) : ℤ) 0 = false) ∧
  (let tail := fun n : ℕ => ∑ d ∈ range 14,
      if cell 782 n ((n - d : ℕ) : ℤ) 0 then (10 : ℤ) ^ d else 0
   ∀ n : ℕ, 22 ≤ n → tail (n + 8) = tail n)

/-- Finite initialization of the axis and the generating function. -/
def H3 : Prop :=
  cell 782 22 1 0 = true ∧ cell 782 22 1 1 = true ∧
  (∀ k : ℕ, 2 ≤ k → k + 14 ≤ 22 → cell 782 22 (k : ℤ) 0 = false) ∧
  (
    let denominator : PowerSeries ℚ :=
      (X - 1) * (X + 1) * (10 * X - 1) * (X ^ 2 + 1) * (100 * X ^ 2 + 1) * (X ^ 4 + 1)
    let numerator : PowerSeries ℚ :=
      100000000000000000000 * X ^ 32 + 101000000000000000000 * X ^ 30 + 1000000000000000000 * X ^ 28 +
      1010000000000000000 * X ^ 27 - 10000000000000000 * X ^ 26 - 9900000000000000 * X ^ 25 -
      100010001000000000000 * X ^ 24 - 101000000000000 * X ^ 23 - 101000099010000000000 * X ^ 22 -
      1010000000000 * X ^ 21 - 999999010000000000 * X ^ 20 - 1010000000000000000 * X ^ 19 +
      9999999900000000 * X ^ 18 + 9899990100000000 * X ^ 17 + 999900000000 * X ^ 16 +
      100990000000000 * X ^ 15 - 990100000000 * X ^ 14 - 100000000 * X ^ 13 -
      100000000 * X ^ 12 - 9999010000 * X ^ 11 - 1000000 * X ^ 10 - 99999900 * X ^ 9 +
      1000000 * X ^ 8 + 990001 * X ^ 7 + 101 * X ^ 6 + 101 * X ^ 5 + X ^ 4 + X ^ 3 +
      101 * X ^ 2 + X + 1
    ∀ n : ℕ, n ≤ 32 → coeff n (mk (fun j => (a j : ℚ)) * denominator) = coeff n numerator)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a284025.main := by
  intro hSupport hTip hInit
  obtain ⟨hTipZeros, hTail⟩ := hTip
  obtain ⟨hAdjacent, hDiagonal, hGap, hCoefficients⟩ := hInit
  have hCore := coreAndGapFromSupport hSupport hTipZeros hAdjacent hDiagonal hGap
  let tail := fun n : ℕ => ∑ d ∈ range 14,
    if cell 782 n ((n - d : ℕ) : ℤ) 0 then (10 : ℤ) ^ d else 0
  have hProfile := axis_decomposition (fun n hn => (hCore n hn).1)
    (fun n hn => (hCore n hn).2)
  have hRecurrence := recurrence_from_profile tail hProfile hTail
  exact ⟨hRecurrence, rule782_generating_function hRecurrence hCoefficients⟩

end OMA.R_oeis_a284025_R1
