import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R3
import Mathlib

/-!
H1 converts a real upper bound on a natural number into its exact natural
floor bound when the real upper bound is nonnegative. H2 is the cofinal
prime cyclic density estimate written as this integer cardinality bound.
Main uses primality to clear the positive denominator and uses H1 to
recover the density inequality, preserving cofinality, constants, and
progression-free conditions. The arithmetic density estimate remains open.
Reuses the original rounding argument of weed1231 from PR 99840 with credit.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R3_H3_R1
open Filter

def H1 : Prop :=
  ∀ (n : ℕ) (x : ℝ), 0 ≤ x → ((n : ℝ) ≤ x ↔ n ≤ ⌊x⌋₊)

def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ C c A : ℝ, 0 < C ∧ 0 < c ∧ 1 < A ∧
    ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ E : Finset (ZMod p),
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
        E.card ≤ ⌊(p : ℝ) * (C * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A))⌋₊

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R3.H3 := by
  intro rounding core K
  obtain ⟨k, hKk, C, c, A, hC, hc, hA, hb⟩ := core K
  refine ⟨k, hKk, C, c, A, hC, hc, hA, ?_⟩
  filter_upwards [hb] with p hp hprime E hfree
  have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr hprime.pos
  have hx : 0 ≤ (p : ℝ) * (C * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A)) :=
    mul_nonneg hp0.le (mul_nonneg hC.le (Real.exp_pos _).le)
  have hcard := (rounding E.card _ hx).mpr (hp hprime E hfree)
  exact (div_le_iff₀ hp0).mpr (by simpa only [mul_comm] using hcard)

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R3_H3_R1
