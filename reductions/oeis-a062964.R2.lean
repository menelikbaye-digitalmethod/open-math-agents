import OMAStatements.S_oeis_a062964
import Mathlib.Tactic

/-!
# Reduction oeis-a062964.R2 of A062964: Pi in hexadecimal

The target (Bailey–Crandall) says `⌊16 * fract (x n)⌋ = a (n+1)` for all `n ≥ 1`, where `x` is a
BBP-type recurrence.  Bailey and Crandall verified this numerically for the first 100000 terms, and it
is still open in general.

Numerical analysis of the recurrence (done outside Lean) identifies the exact BBP-type identity
`π = ∑_{j≥1} c_j / 16^(j-1)`, where `c_j = (120j²-89j+16)/(512j⁴-1024j³+712j²-206j+21)`, so
`T n = π * 16^(n-1) - x n` is the (positive) tail.  The target splits into:

* `H1`: the analytic tail bound `0 < T n < 1/16` for `n ≥ 17` (a consequence of the BBP identity;
  formalizing the identity is the missing analytic step);
* `H2`: the separation of `x n` from `⌊π*16^(n-1)⌋` and from the next hexadecimal boundary for
  `n ≥ 17` (the "digits never land on a boundary" statement, verified numerically to 100000 terms).

The finite range `1 ≤ n ≤ 16` is proved completely below from Mathlib's 20-digit bounds on `π`.

Credit: @hafidh561
-/

namespace OMA.R_oeis_a062964_R2

open OMA.S_oeis_a062964

/-- Analytic part of the tail: the BBP remainder `π * 16^(n-1) - x n` is positive and below `1/16`. -/
def H1 : Prop := ∀ n : ℕ, 17 ≤ n →
  0 < Real.pi * (16:ℝ)^(n-1) - (x n : ℝ) ∧
  Real.pi * (16:ℝ)^(n-1) - (x n : ℝ) < 1/16

/-- Digit part of the tail: no borrowing, and the remainder stays below the next hexadecimal
boundary of the fractional part of `π * 16^(n-1)`. -/
def H2 : Prop := ∀ n : ℕ, 17 ≤ n →
  (⌊Real.pi * (16:ℝ)^(n-1)⌋ : ℝ) < (x n : ℝ) ∧
  16 * (Real.pi * (16:ℝ)^(n-1) - (x n : ℝ)) ≤
    Int.fract (16 * Int.fract (Real.pi * (16:ℝ)^(n-1)))

lemma pi_floor_1 : ⌊Real.pi * (16:ℝ)^1⌋ = (50:ℤ) := by
  rw [Int.floor_eq_iff]
  constructor
  · have h := Real.pi_gt_d20; push_cast; nlinarith
  · have h := Real.pi_lt_d20; push_cast; nlinarith

lemma a_2 : a 2 = 2 := by
  simp only [a]
  rw [pi_floor_1]
  norm_num

lemma pi_floor_2 : ⌊Real.pi * (16:ℝ)^2⌋ = (804:ℤ) := by
  rw [Int.floor_eq_iff]
  constructor
  · have h := Real.pi_gt_d20; push_cast; nlinarith
  · have h := Real.pi_lt_d20; push_cast; nlinarith

lemma a_3 : a 3 = 4 := by
  simp only [a]
  rw [pi_floor_2]
  norm_num

lemma pi_floor_3 : ⌊Real.pi * (16:ℝ)^3⌋ = (12867:ℤ) := by
  rw [Int.floor_eq_iff]
  constructor
  · have h := Real.pi_gt_d20; push_cast; nlinarith
  · have h := Real.pi_lt_d20; push_cast; nlinarith

lemma a_4 : a 4 = 3 := by
  simp only [a]
  rw [pi_floor_3]
  norm_num

lemma pi_floor_4 : ⌊Real.pi * (16:ℝ)^4⌋ = (205887:ℤ) := by
  rw [Int.floor_eq_iff]
  constructor
  · have h := Real.pi_gt_d20; push_cast; nlinarith
  · have h := Real.pi_lt_d20; push_cast; nlinarith

lemma a_5 : a 5 = 15 := by
  simp only [a]
  rw [pi_floor_4]
  norm_num

lemma pi_floor_5 : ⌊Real.pi * (16:ℝ)^5⌋ = (3294198:ℤ) := by
  rw [Int.floor_eq_iff]
  constructor
  · have h := Real.pi_gt_d20; push_cast; nlinarith
  · have h := Real.pi_lt_d20; push_cast; nlinarith

lemma a_6 : a 6 = 6 := by
  simp only [a]
  rw [pi_floor_5]
  norm_num

lemma pi_floor_6 : ⌊Real.pi * (16:ℝ)^6⌋ = (52707178:ℤ) := by
  rw [Int.floor_eq_iff]
  constructor
  · have h := Real.pi_gt_d20; push_cast; nlinarith
  · have h := Real.pi_lt_d20; push_cast; nlinarith

lemma a_7 : a 7 = 10 := by
  simp only [a]
  rw [pi_floor_6]
  norm_num

lemma pi_floor_7 : ⌊Real.pi * (16:ℝ)^7⌋ = (843314856:ℤ) := by
  rw [Int.floor_eq_iff]
  constructor
  · have h := Real.pi_gt_d20; push_cast; nlinarith
  · have h := Real.pi_lt_d20; push_cast; nlinarith

lemma a_8 : a 8 = 8 := by
  simp only [a]
  rw [pi_floor_7]
  norm_num

lemma pi_floor_8 : ⌊Real.pi * (16:ℝ)^8⌋ = (13493037704:ℤ) := by
  rw [Int.floor_eq_iff]
  constructor
  · have h := Real.pi_gt_d20; push_cast; nlinarith
  · have h := Real.pi_lt_d20; push_cast; nlinarith

lemma a_9 : a 9 = 8 := by
  simp only [a]
  rw [pi_floor_8]
  norm_num

lemma pi_floor_9 : ⌊Real.pi * (16:ℝ)^9⌋ = (215888603272:ℤ) := by
  rw [Int.floor_eq_iff]
  constructor
  · have h := Real.pi_gt_d20; push_cast; nlinarith
  · have h := Real.pi_lt_d20; push_cast; nlinarith

lemma a_10 : a 10 = 8 := by
  simp only [a]
  rw [pi_floor_9]
  norm_num

lemma pi_floor_10 : ⌊Real.pi * (16:ℝ)^10⌋ = (3454217652357:ℤ) := by
  rw [Int.floor_eq_iff]
  constructor
  · have h := Real.pi_gt_d20; push_cast; nlinarith
  · have h := Real.pi_lt_d20; push_cast; nlinarith

lemma a_11 : a 11 = 5 := by
  simp only [a]
  rw [pi_floor_10]
  norm_num

lemma pi_floor_11 : ⌊Real.pi * (16:ℝ)^11⌋ = (55267482437722:ℤ) := by
  rw [Int.floor_eq_iff]
  constructor
  · have h := Real.pi_gt_d20; push_cast; nlinarith
  · have h := Real.pi_lt_d20; push_cast; nlinarith

lemma a_12 : a 12 = 10 := by
  simp only [a]
  rw [pi_floor_11]
  norm_num

lemma pi_floor_12 : ⌊Real.pi * (16:ℝ)^12⌋ = (884279719003555:ℤ) := by
  rw [Int.floor_eq_iff]
  constructor
  · have h := Real.pi_gt_d20; push_cast; nlinarith
  · have h := Real.pi_lt_d20; push_cast; nlinarith

lemma a_13 : a 13 = 3 := by
  simp only [a]
  rw [pi_floor_12]
  norm_num

lemma pi_floor_13 : ⌊Real.pi * (16:ℝ)^13⌋ = (14148475504056880:ℤ) := by
  rw [Int.floor_eq_iff]
  constructor
  · have h := Real.pi_gt_d20; push_cast; nlinarith
  · have h := Real.pi_lt_d20; push_cast; nlinarith

lemma a_14 : a 14 = 0 := by
  simp only [a]
  rw [pi_floor_13]
  norm_num

lemma pi_floor_14 : ⌊Real.pi * (16:ℝ)^14⌋ = (226375608064910088:ℤ) := by
  rw [Int.floor_eq_iff]
  constructor
  · have h := Real.pi_gt_d20; push_cast; nlinarith
  · have h := Real.pi_lt_d20; push_cast; nlinarith

lemma a_15 : a 15 = 8 := by
  simp only [a]
  rw [pi_floor_14]
  norm_num

lemma pi_floor_15 : ⌊Real.pi * (16:ℝ)^15⌋ = (3622009729038561421:ℤ) := by
  rw [Int.floor_eq_iff]
  constructor
  · have h := Real.pi_gt_d20; push_cast; nlinarith
  · have h := Real.pi_lt_d20; push_cast; nlinarith

lemma a_16 : a 16 = 13 := by
  simp only [a]
  rw [pi_floor_15]
  norm_num

lemma pi_floor_16 : ⌊Real.pi * (16:ℝ)^16⌋ = (57952155664616982739:ℤ) := by
  rw [Int.floor_eq_iff]
  constructor
  · have h := Real.pi_gt_d20; push_cast; nlinarith
  · have h := Real.pi_lt_d20; push_cast; nlinarith

lemma a_17 : a 17 = 3 := by
  simp only [a]
  rw [pi_floor_16]
  norm_num

lemma fract_ratCast (q : ℚ) : ((Int.fract q : ℚ) : ℝ) = Int.fract (q : ℝ) := by
  unfold Int.fract
  push_cast
  rw [Rat.floor_cast]

lemma floor_mul_fract (u : ℝ) :
    ⌊16 * Int.fract u⌋ = ⌊16 * u⌋ - 16 * ⌊u⌋ := by
  have h : 16 * Int.fract u = 16 * u - ((16 * ⌊u⌋ : ℤ) : ℝ) := by
    unfold Int.fract; push_cast; ring
  rw [h, Int.floor_sub_intCast]

/-- The fractional part of `π * 16^(n-1)`, scaled by 16, is the `n`-th hexadecimal digit of `π`. -/
lemma digit_identity (n : ℕ) (hn : 1 ≤ n) :
    ⌊16 * Int.fract (Real.pi * (16:ℝ)^(n-1))⌋ = a (n+1) := by
  unfold a
  rw [Nat.add_sub_cancel]
  have hp : (16:ℝ)^n = 16 * (16:ℝ)^(n-1) := by
    rw [← pow_succ']; congr 1; omega
  have hu : (16:ℝ) * (Real.pi * (16:ℝ)^(n-1)) = Real.pi * (16:ℝ)^n := by
    rw [hp]; ring
  have hstep : ⌊16 * (Real.pi * (16:ℝ)^(n-1))⌋ =
      ⌊16 * Int.fract (Real.pi * (16:ℝ)^(n-1))⌋ + 16 * ⌊Real.pi * (16:ℝ)^(n-1)⌋ := by
    linarith [floor_mul_fract (Real.pi * (16:ℝ)^(n-1))]
  have hA : ⌊Real.pi * (16:ℝ)^n⌋ = 16 * ⌊Real.pi * (16:ℝ)^(n-1)⌋ +
      ⌊16 * Int.fract (Real.pi * (16:ℝ)^(n-1))⌋ := by
    rw [← hu, hstep]; ring
  have h0 : 0 ≤ ⌊16 * Int.fract (Real.pi * (16:ℝ)^(n-1))⌋ := by
    rw [Int.le_floor]
    push_cast
    exact mul_nonneg (by norm_num) (Int.fract_nonneg _)
  have h16 : ⌊16 * Int.fract (Real.pi * (16:ℝ)^(n-1))⌋ < 16 := by
    rw [Int.floor_lt]
    push_cast
    have hlt : 16 * Int.fract (Real.pi * (16:ℝ)^(n-1)) < 16 * (1:ℝ) :=
      mul_lt_mul_of_pos_left (Int.fract_lt_one _) (by norm_num)
    simpa using hlt
  rw [hA, show 16 * ⌊Real.pi * (16:ℝ)^(n-1)⌋ + ⌊16 * Int.fract (Real.pi * (16:ℝ)^(n-1))⌋
      = ⌊16 * Int.fract (Real.pi * (16:ℝ)^(n-1))⌋ + 16 * ⌊Real.pi * (16:ℝ)^(n-1)⌋ by ring,
    Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 h16]

/-- If the BBP remainder is in `(0, 1/16)` and the next digit does not sit on a boundary, then the
recurrence's fractional part and the fractional part of `π * 16^(n-1)` have the same 16-scaled floor. -/
lemma tail_floor (n : ℕ)
    (hT0 : 0 < Real.pi * (16:ℝ)^(n-1) - (x n : ℝ))
    (_hT16 : Real.pi * (16:ℝ)^(n-1) - (x n : ℝ) < 1/16)
    (hnb : (⌊Real.pi * (16:ℝ)^(n-1)⌋ : ℝ) < (x n : ℝ))
    (hgap : 16 * (Real.pi * (16:ℝ)^(n-1) - (x n : ℝ)) ≤
      Int.fract (16 * Int.fract (Real.pi * (16:ℝ)^(n-1)))) :
    ⌊16 * Int.fract (x n : ℝ)⌋ = ⌊16 * Int.fract (Real.pi * (16:ℝ)^(n-1))⌋ := by
  set u : ℝ := Real.pi * (16:ℝ)^(n-1) with hu
  set T : ℝ := u - (x n : ℝ) with hT
  set m : ℤ := ⌊u⌋ with hm
  set d : ℤ := ⌊16 * Int.fract u⌋ with hd
  have hxr : (x n : ℝ) = u - T := by rw [hT]; ring
  have hTpos : 0 < T := by rw [hT]; exact hT0
  have hnb' : (m:ℝ) < u - T := by rw [← hxr]; exact hnb
  have hupper : u < (m:ℝ) + 1 := by rw [hm]; exact Int.lt_floor_add_one u
  have hfloor_x : ⌊(x n : ℝ)⌋ = m := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [hxr]; linarith
    · rw [hxr]; linarith
  have hfrac : Int.fract (x n : ℝ) = Int.fract u - T := by
    unfold Int.fract
    rw [hfloor_x, hxr]
    ring
  have hgap' : 16 * T ≤ Int.fract (16 * Int.fract u) := by
    rw [hT, hu]; exact hgap
  have hsplit : 16 * Int.fract u = (d:ℝ) + Int.fract (16 * Int.fract u) := by
    rw [hd]
    exact (Int.floor_add_fract (16 * Int.fract u)).symm
  rw [Int.floor_eq_iff]
  constructor
  · rw [hfrac]; linarith
  · rw [hfrac]
    have h1 := Int.fract_lt_one (16 * Int.fract u)
    linarith

lemma tail_claim (n : ℕ) (_h17 : 17 ≤ n) (hn : 1 ≤ n)
    (hT0 : 0 < Real.pi * (16:ℝ)^(n-1) - (x n : ℝ))
    (hT16 : Real.pi * (16:ℝ)^(n-1) - (x n : ℝ) < 1/16)
    (hnb : (⌊Real.pi * (16:ℝ)^(n-1)⌋ : ℝ) < (x n : ℝ))
    (hgap : 16 * (Real.pi * (16:ℝ)^(n-1) - (x n : ℝ)) ≤
      Int.fract (16 * Int.fract (Real.pi * (16:ℝ)^(n-1)))) :
    ⌊16 * Int.fract (x n)⌋ = a (n+1) := by
  have hreal := tail_floor n hT0 hT16 hnb hgap
  have hcast : ((16 * Int.fract (x n) : ℚ) : ℝ) = 16 * Int.fract (x n : ℝ) := by
    rw [Rat.cast_mul]
    norm_num
  rw [← Rat.floor_cast (α := ℝ) (16 * Int.fract (x n)), hcast, hreal]
  exact digit_identity n hn

lemma finite_part : ∀ n : ℕ, 1 ≤ n → n ≤ 16 → ⌊16 * Int.fract (x n)⌋ = a (n + 1) := by
  intro n h1 h16
  interval_cases n
  · rw [a_2]; decide +kernel
  · rw [a_3]; decide +kernel
  · rw [a_4]; decide +kernel
  · rw [a_5]; decide +kernel
  · rw [a_6]; decide +kernel
  · rw [a_7]; decide +kernel
  · rw [a_8]; decide +kernel
  · rw [a_9]; decide +kernel
  · rw [a_10]; decide +kernel
  · rw [a_11]; decide +kernel
  · rw [a_12]; decide +kernel
  · rw [a_13]; decide +kernel
  · rw [a_14]; decide +kernel
  · rw [a_15]; decide +kernel
  · rw [a_16]; decide +kernel
  · rw [a_17]; decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a062964.main := by
  intro h1 h2 n hn
  by_cases hN : n ≤ 16
  · exact finite_part n hn hN
  · have h17 : 17 ≤ n := by omega
    obtain ⟨hT0, hT16⟩ := h1 n h17
    obtain ⟨hnb, hgap⟩ := h2 n h17
    exact tail_claim n h17 hn hT0 hT16 hnb hgap

end OMA.R_oeis_a062964_R2
