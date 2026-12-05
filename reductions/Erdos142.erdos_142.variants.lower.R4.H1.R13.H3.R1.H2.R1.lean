import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R1
import Mathlib

/-!
H1 absorbs a constant prefactor into a smaller polynomial decay exponent:
C*j^(-(1+2*epsilon)) <= j^(-(1+epsilon)) eventually. H2 retains the open
dyadic pointwise density bound, allowing a positive constant prefactor.
Main applies H1 and halves epsilon to recover the parent's normalization.
The underlying progression-free density estimate remains a hypothesis.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R1_H2_R1
open Erdos142 Filter Real

def H1 : Prop :=
  ∀ ε C : ℝ, 0 < ε → 0 < C → ∀ᶠ j : ℕ in atTop,
    C * (j : ℝ) ^ (-(1 + 2 * ε)) ≤ (j : ℝ) ^ (-(1 + ε))

def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ᶠ j : ℕ in atTop,
    (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j ≤ C * (j : ℝ) ^ (-(1 + 2 * ε))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R1.H2 := by
  intro absorb core k hk
  obtain ⟨ε, C, hε, hC, hb⟩ := core k hk
  refine ⟨ε / 2, half_pos hε, ?_⟩
  filter_upwards [hb, absorb ε C hε hC] with j hj hcomp
  have heq : -(1 + 2 * (ε / 2)) = -(1 + ε) := by ring
  rw [heq]
  exact hj.trans hcomp

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R1_H2_R1
