import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R3_H2_R1
import Mathlib

/-!
H1 characterizes a natural number bounded by a nonnegative real number as
bounded by its natural floor. H2 retains the eventual cyclic cardinal bound
as an exact integer inequality with that floor. Main applies H1 using the
nonnegativity of C times the prime size times an exponential. The same
constants and every prime and progression-free condition are preserved.
The eventual arithmetic density estimate remains an independent open core.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R3_H2_R1_H1_R1
open Erdos142 Filter Real

def H1 : Prop :=
  ∀ (n : ℕ) (x : ℝ), 0 ≤ x → ((n : ℝ) ≤ x ↔ n ≤ ⌊x⌋₊)

def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      E.card ≤ ⌊C * (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ (1 + η))⌋₊

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R3_H2_R1.H1 := by
  intro rounding core k hk
  obtain ⟨C, c, η, hC, hc, hη, hb⟩ := core k hk
  refine ⟨C, c, η, hC, hc, hη, ?_⟩
  filter_upwards [hb] with p hp hprime E hfree
  have hx : 0 ≤ C * (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ (1 + η)) :=
    mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg p)) (Real.exp_pos _).le
  exact (rounding E.card _ hx).mpr (hp hprime E hfree)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R3_H2_R1_H1_R1
