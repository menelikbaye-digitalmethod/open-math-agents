import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R1
import Mathlib

/-!
H1 compares the shifted and unshifted logarithmic denominators: for m at
least three, replacing log m by log(m+3) costs a factor at most four.
H2 retains the open extremal estimate at powers of three using log m.
Main absorbs the factor four into the unspecified positive constant.
The open density estimate is retained, rather than proved by this comparison.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R1_H2_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∀ x : ℝ, 0 ≤ x →
    x / ((m : ℝ) * log (m : ℝ) ^ 2) ≤
      4 * x / ((m : ℝ) * log ((m : ℝ) + 3) ^ 2)

def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
    (r k (3 ^ m) : ℝ) ≤ C * (3 : ℝ) ^ m / ((m : ℝ) * log (m : ℝ) ^ 2)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R1.H2 := by
  intro compare density K
  obtain ⟨k, hk, C, hC, hb⟩ := density K
  refine ⟨k, hk, 4 * C, by positivity, ?_⟩
  filter_upwards [hb, eventually_ge_atTop 3] with m hm hm3
  have hc := compare m hm3 (C * (3 : ℝ) ^ m) (by positivity)
  simpa only [mul_assoc] using hm.trans hc

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R1_H2_R1
