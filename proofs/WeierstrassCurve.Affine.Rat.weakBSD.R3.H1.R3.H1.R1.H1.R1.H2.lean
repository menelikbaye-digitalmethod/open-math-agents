import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1
import Mathlib

/-! Conserved quadratic form of the second-order recurrence. -/

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1.H2 := by
  unfold OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1.H2
  intro a s x hs ha h0 h1 hrec
  have hab := abs_le.mp ha
  have ha2 : a ^ 2 ≤ (2 * s) ^ 2 := by nlinarith [hab.1, hab.2]
  have hinv : ∀ k : ℕ,
      x (k + 1) ^ 2 - a * x (k + 1) * x k + s ^ 2 * x k ^ 2 = (s ^ (k + 1)) ^ 2 := by
    intro k
    induction k with
    | zero =>
      show x 1 ^ 2 - a * x 1 * x 0 + s ^ 2 * x 0 ^ 2 = (s ^ 1) ^ 2
      rw [h0, h1]
      ring
    | succ n ih =>
      have e : x (n + 1 + 1) = a * x (n + 1) - s ^ 2 * x n := hrec n
      rw [e]
      linear_combination s ^ 2 * ih
  have hstep : ∀ k : ℕ, |x (k + 1)| ≤ s * |x k| + s ^ (k + 1) := by
    intro k
    have hI := hinv k
    have ht : 0 ≤ s ^ (k + 1) := pow_nonneg hs _
    have hd : (x (k + 1) - a * x k / 2) ^ 2 ≤ (s ^ (k + 1)) ^ 2 := by
      rw [← hI]
      nlinarith [mul_nonneg (sub_nonneg.mpr ha2) (sq_nonneg (x k))]
    have hd' : |x (k + 1) - a * x k / 2| ≤ s ^ (k + 1) := by
      first
        | (have hsq := sq_le_sq.mp hd
           rwa [abs_of_nonneg ht] at hsq)
        | exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hav : |a * x k / 2| ≤ s * |x k| := by
      rw [abs_div, abs_mul, abs_two]
      have hm := mul_le_mul_of_nonneg_right ha (abs_nonneg (x k))
      linarith
    have h1' := abs_le.mp hd'
    have h2' := abs_le.mp hav
    rw [abs_le]
    constructor <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2]
  intro k
  induction k with
  | zero =>
    rw [h0]
    norm_num
  | succ n ih =>
    have h := hstep n
    have h2 : s * |x n| ≤ s * ((n + 1) * s ^ n) := mul_le_mul_of_nonneg_left ih hs
    have h3 : s * (((n : ℝ) + 1) * s ^ n) + s ^ (n + 1) = ((n : ℝ) + 1 + 1) * s ^ (n + 1) := by
      ring
    push_cast
    linarith
