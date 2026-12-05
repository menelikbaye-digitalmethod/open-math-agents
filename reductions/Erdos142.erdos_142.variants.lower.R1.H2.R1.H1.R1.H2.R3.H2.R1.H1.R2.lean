import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3_H2_R1
import Mathlib

/-!
H1 is the exact natural-floor criterion for a nonnegative real upper bound.
H2 retains the eventual quasipolynomial bound on the extremal progression-free
cardinality, expressed as the corresponding integer inequality. Main proves
the upper bound nonnegative and applies H1, preserving the constants, the
eventual quantifier, and the progression-length condition. The density core
remains open. Reuses the original rounding argument of weed1231 from PR 99840
on this distinct parent with credit.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R2
open Erdos142 Filter Real

def H1 : Prop :=
  ∀ (n : ℕ) (x : ℝ), 0 ≤ x → ((n : ℝ) ≤ x ↔ n ≤ ⌊x⌋₊)

def H2 : Prop :=
  ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    r 6 N ≤ ⌊(N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)⌋₊

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3_H2_R1.H1 := by
  intro rounding core
  obtain ⟨A, c, hA, hc, hb⟩ := core
  refine ⟨A, c, hA, hc, ?_⟩
  filter_upwards [hb] with N hN
  have hx : 0 ≤ (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) :=
    mul_nonneg (Nat.cast_nonneg N) (Real.exp_pos _).le
  exact (rounding (r 6 N) _ hx).mpr hN

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R2
