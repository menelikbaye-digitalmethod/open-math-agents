import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
H1 is the exact natural-floor criterion for a nonnegative real upper bound.
H2 retains the open four-term dyadic density estimate as an integer bound
with that natural floor. Main uses positivity of the dyadic scale and the
exponential and applies H1, preserving both constants and the eventual
quantifier. The progression-free density core remains open.
Original rounding argument of weed1231 from PR 99840 reused on this distinct
parent with credit.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H1_R1_H2_R1_H2_R1
open Erdos142 Filter Real

def H1 : Prop :=
  ∀ (n : ℕ) (x : ℝ), 0 ≤ x → ((n : ℝ) ≤ x ↔ n ≤ ⌊x⌋₊)

def H2 : Prop :=
  ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ m : ℕ in atTop,
    r 4 (2 ^ m) ≤ ⌊(2 : ℝ) ^ m * exp (-c * log (m : ℝ) ^ A)⌋₊

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H1_R1_H2_R1.H2 := by
  intro rounding core
  obtain ⟨A, c, hA, hc, hb⟩ := core
  refine ⟨A, c, hA, hc, ?_⟩
  filter_upwards [hb] with m hm
  have hx : 0 ≤ (2 : ℝ) ^ m * exp (-c * log (m : ℝ) ^ A) :=
    mul_nonneg (pow_nonneg (by norm_num) m) (exp_pos _).le
  exact (rounding (r 4 (2 ^ m)) _ hx).mpr hm

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H1_R1_H2_R1_H2_R1
