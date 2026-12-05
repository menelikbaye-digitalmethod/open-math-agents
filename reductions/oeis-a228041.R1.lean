import OMAStatements.S_oeis_a228041
import Mathlib.Tactic

-- Reduction oeis-a228041.R1 of A228041: Decimal expansion of sum of reciprocals, row 3 of Wythoff array, W = A035513.
-- Credit: @hafidh561
-- Rows 1 to 5 of the Wythoff array are shifted Fibonacci or Lucas sequences:
-- row 1 = F(k+2), row 2 = F(k+2)+F(k+4) (Lucas), row 3 = 2F(k+4), row 4 = 3F(k+4), row 5 = 4F(k+4).
-- Andre-Jeannin's theorem gives irrationality of the reciprocal sums of the Fibonacci and Lucas tails;
-- we prove rows 2 to 5 from those two known theorems and leave the remaining rows n = 1 and n >= 6.
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a228041_R1

open OMA.S_oeis_a228041

/-- Andre-Jeannin (1989): the tail of the reciprocal Fibonacci series is irrational. -/
def H1 : Prop := Irrational (∑' k : ℕ, (1 : ℝ) / (Nat.fib (k + 4) : ℝ))

/-- Andre-Jeannin's theorem for the Lucas numbers `L (k+3) = F (k+2) + F (k+4)`. -/
def H2 : Prop :=
  Irrational (∑' k : ℕ, (1 : ℝ) / ((Nat.fib (k + 2) + Nat.fib (k + 4) : ℕ) : ℝ))

/-- The conjecture for row 1 and for all rows from row 6 on. -/
def H3 : Prop :=
  ∀ n : ℕ, (n = 1 ∨ 6 ≤ n) → Irrational (∑' k : ℕ, (1 : ℝ) / (wy n k : ℝ))

lemma gr_lo : (8 : ℝ) / 5 ≤ Real.goldenRatio := by
  rw [Real.goldenRatio]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]

lemma gr_hi : Real.goldenRatio < 13 / 8 := by
  rw [Real.goldenRatio]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]

lemma gfloor {x : ℝ} (h0 : 0 ≤ x) {m : ℕ} (h1 : (m : ℝ) ≤ x) (h2 : x < (m : ℝ) + 1) :
    ⌊x⌋₊ = m :=
  (Nat.floor_eq_iff h0).mpr ⟨h1, h2⟩

lemma fl2 : ⌊((2 : ℕ) : ℝ) * Real.goldenRatio⌋₊ = 3 := by
  apply gfloor (by positivity) <;> push_cast <;> nlinarith [gr_lo, gr_hi]

lemma fl3 : ⌊((3 : ℕ) : ℝ) * Real.goldenRatio⌋₊ = 4 := by
  apply gfloor (by positivity) <;> push_cast <;> nlinarith [gr_lo, gr_hi]

lemma fl4 : ⌊((4 : ℕ) : ℝ) * Real.goldenRatio⌋₊ = 6 := by
  apply gfloor (by positivity) <;> push_cast <;> nlinarith [gr_lo, gr_hi]

lemma fl5 : ⌊((5 : ℕ) : ℝ) * Real.goldenRatio⌋₊ = 8 := by
  apply gfloor (by positivity) <;> push_cast <;> nlinarith [gr_lo, gr_hi]

lemma fl6 : ⌊((6 : ℕ) : ℝ) * Real.goldenRatio⌋₊ = 9 := by
  apply gfloor (by positivity) <;> push_cast <;> nlinarith [gr_lo, gr_hi]

lemma fl8 : ⌊((8 : ℕ) : ℝ) * Real.goldenRatio⌋₊ = 12 := by
  apply gfloor (by positivity) <;> push_cast <;> nlinarith [gr_lo, gr_hi]

lemma fl3sq : ⌊((3 : ℕ) : ℝ) * Real.goldenRatio ^ 2⌋₊ = 7 := by
  rw [Real.goldenRatio_sq]
  apply gfloor (by positivity) <;> push_cast <;> nlinarith [gr_lo, gr_hi]

lemma fl4sq : ⌊((4 : ℕ) : ℝ) * Real.goldenRatio ^ 2⌋₊ = 10 := by
  rw [Real.goldenRatio_sq]
  apply gfloor (by positivity) <;> push_cast <;> nlinarith [gr_lo, gr_hi]

lemma fl6sq : ⌊((6 : ℕ) : ℝ) * Real.goldenRatio ^ 2⌋₊ = 15 := by
  rw [Real.goldenRatio_sq]
  apply gfloor (by positivity) <;> push_cast <;> nlinarith [gr_lo, gr_hi]

lemma fl8sq : ⌊((8 : ℕ) : ℝ) * Real.goldenRatio ^ 2⌋₊ = 20 := by
  rw [Real.goldenRatio_sq]
  apply gfloor (by positivity) <;> push_cast <;> nlinarith [gr_lo, gr_hi]

lemma wy_two (k : ℕ) : wy 2 k = Nat.fib (k + 2) + Nat.fib (k + 4) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => rw [wy, fl2, fl3]; norm_num [Nat.fib]
    | 1 => rw [wy, fl2, fl3sq]; norm_num [Nat.fib]
    | (j + 2) =>
      rw [wy, ih j (by omega), ih (j + 1) (by omega)]
      simp only [show j + 2 + 2 = j + 4 by omega, show j + 2 + 4 = j + 6 by omega,
        show j + 1 + 2 = j + 3 by omega, show j + 1 + 4 = j + 5 by omega]
      have hD : Nat.fib (j + 4) = Nat.fib (j + 2) + Nat.fib (j + 3) := by
        have h := Nat.fib_add_two (n := j + 2)
        simpa [show j + 2 + 2 = j + 4 by omega, show j + 2 + 1 = j + 3 by omega] using h
      have hF : Nat.fib (j + 6) = Nat.fib (j + 4) + Nat.fib (j + 5) := by
        have h := Nat.fib_add_two (n := j + 4)
        simpa [show j + 4 + 2 = j + 6 by omega, show j + 4 + 1 = j + 5 by omega] using h
      simp only [hD, hF]
      ring

lemma wy_three (k : ℕ) : wy 3 k = 2 * Nat.fib (k + 4) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => rw [wy, fl3, fl4]; norm_num [Nat.fib]
    | 1 => rw [wy, fl3, fl4sq]; norm_num [Nat.fib]
    | (j + 2) =>
      rw [wy, ih j (by omega), ih (j + 1) (by omega), Nat.fib_add_two (n := j + 4)]
      ring

lemma wy_four (k : ℕ) : wy 4 k = 3 * Nat.fib (k + 4) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => rw [wy, fl4, fl6]; norm_num [Nat.fib]
    | 1 => rw [wy, fl4, fl6sq]; norm_num [Nat.fib]
    | (j + 2) =>
      rw [wy, ih j (by omega), ih (j + 1) (by omega), Nat.fib_add_two (n := j + 4)]
      ring

lemma wy_five (k : ℕ) : wy 5 k = 4 * Nat.fib (k + 4) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => rw [wy, fl5, fl8]; norm_num [Nat.fib]
    | 1 => rw [wy, fl5, fl8sq]; norm_num [Nat.fib]
    | (j + 2) =>
      rw [wy, ih j (by omega), ih (j + 1) (by omega), Nat.fib_add_two (n := j + 4)]
      ring

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a228041.main := by
  intro h1 h2 h3 n hn
  rcases Nat.lt_or_ge n 6 with hlt | hge
  · interval_cases n
    · exact h3 1 (Or.inl rfl)
    · have hw : ∀ k, wy 2 k = Nat.fib (k + 2) + Nat.fib (k + 4) := wy_two
      simp only [hw]
      exact h2
    · have hw : ∀ k, wy 3 k = 2 * Nat.fib (k + 4) := wy_three
      simp only [hw]
      have key : (∑' k : ℕ, (1 : ℝ) / ((2 * Nat.fib (k + 4) : ℕ) : ℝ))
          = ((1 / 2 : ℚ) : ℝ) * ∑' k : ℕ, (1 : ℝ) / (Nat.fib (k + 4) : ℝ) := by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro k
        push_cast
        ring
      rw [key]
      exact h1.ratCast_mul (q := (1 / 2 : ℚ)) (by norm_num)
    · have hw : ∀ k, wy 4 k = 3 * Nat.fib (k + 4) := wy_four
      simp only [hw]
      have key : (∑' k : ℕ, (1 : ℝ) / ((3 * Nat.fib (k + 4) : ℕ) : ℝ))
          = ((1 / 3 : ℚ) : ℝ) * ∑' k : ℕ, (1 : ℝ) / (Nat.fib (k + 4) : ℝ) := by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro k
        push_cast
        ring
      rw [key]
      exact h1.ratCast_mul (q := (1 / 3 : ℚ)) (by norm_num)
    · have hw : ∀ k, wy 5 k = 4 * Nat.fib (k + 4) := wy_five
      simp only [hw]
      have key : (∑' k : ℕ, (1 : ℝ) / ((4 * Nat.fib (k + 4) : ℕ) : ℝ))
          = ((1 / 4 : ℚ) : ℝ) * ∑' k : ℕ, (1 : ℝ) / (Nat.fib (k + 4) : ℝ) := by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro k
        push_cast
        ring
      rw [key]
      exact h1.ratCast_mul (q := (1 / 4 : ℚ)) (by norm_num)
  · exact h3 n (Or.inr hge)

end OMA.R_oeis_a228041_R1
