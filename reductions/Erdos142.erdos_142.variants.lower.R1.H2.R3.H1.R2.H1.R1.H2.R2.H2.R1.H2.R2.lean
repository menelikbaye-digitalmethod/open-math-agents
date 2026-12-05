import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2_H2_R1
import Mathlib

/-!
H1 characterizes a natural number bounded by a nonnegative real number as
bounded by its natural floor. H2 retains the eventual prime-logarithmic
cyclic cardinal bound as that exact integer inequality. Main uses positivity
of C and the exponential to recover the real inequality with the same
constants and all prime and progression-free conditions. The arithmetic
density estimate remains open. The original rounding argument of weed1231
from PR 99840 is reused on this distinct parent with credit.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2_H2_R1_H2_R2
open Erdos142 Filter

def H1 : Prop :=
  ∀ (n : ℕ) (x : ℝ), 0 ≤ x → ((n : ℝ) ≤ x ↔ n ≤ ⌊x⌋₊)

def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      E.card ≤ ⌊C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε)⌋₊

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2_H2_R1.H2 := by
  intro rounding core k hk
  obtain ⟨C, c, ε, hC, hc, hε, hb⟩ := core k hk
  refine ⟨C, c, ε, hC, hc, hε, ?_⟩
  filter_upwards [hb] with p hp hprime E hfree
  have hx : 0 ≤ C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) :=
    mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg p)) (Real.exp_pos _).le
  exact (rounding E.card _ hx).mpr (hp hprime E hfree)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2_H2_R1_H2_R2
