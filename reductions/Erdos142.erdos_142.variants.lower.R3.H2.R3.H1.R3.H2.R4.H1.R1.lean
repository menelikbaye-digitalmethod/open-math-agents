import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R3_H2_R4
import Mathlib.Analysis.PSeries

/-!
# A quantitative extremal estimate implies summability at the scales `3^j`

The target is step H1 of reduction R3.H2.R3.H1.R3.H2.R4 of Erdős 142: the normalised
four-term extremal numbers `r 4 (3^j) / 3^j` are summable over `j`.

The published bounds on `r 4 N` are quantitative estimates. This reduction isolates that
quantitative input: H1 is the explicit bound `r 4 (3^j) ≤ C · 3^j / (j+1)^2` at the scale
`3^j`, and H2 is the nonnegativity of the extremal numbers. Given those two, summability is a
comparison with the convergent series `∑ 1/(j+1)^2`, so the difficulty of the step is moved
entirely into H1 — exactly the form in which the corresponding bound is proved in the
literature, as opposed to the abstract summability statement.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R3_H2_R4_H1_R1

open Erdos142

/-- The quantitative extremal bound at the scales `3^j`: a square-root-logarithmic saving. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ,
    (r 4 (3 ^ j) : ℝ) ≤ C * (3 : ℝ) ^ j / ((j : ℝ) + 1) ^ 2

/-- The extremal numbers are nonnegative. -/
def H2 : Prop := ∀ j : ℕ, (0 : ℝ) ≤ (r 4 (3 ^ j) : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R3_H2_R4.H1 := by
  rintro ⟨C, hCpos, hC⟩ hnn
  have hshift : Summable (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1) ^ 2) := by
    have h1 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr h1
  have hmaj : Summable (fun j : ℕ => C * ((1 : ℝ) / ((j : ℝ) + 1) ^ 2)) := hshift.mul_left C
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hmaj
  · exact div_nonneg (hnn j) (by positivity)
  · have h3 : (0 : ℝ) < (3 : ℝ) ^ j := by positivity
    have hle := hC j
    have hdiv := div_le_div_of_nonneg_right hle h3.le
    have heq : (C * (3 : ℝ) ^ j / ((j : ℝ) + 1) ^ 2) / (3 : ℝ) ^ j
        = C * ((1 : ℝ) / ((j : ℝ) + 1) ^ 2) := by
      field_simp
    rw [heq] at hdiv
    exact hdiv

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R3_H2_R4_H1_R1
