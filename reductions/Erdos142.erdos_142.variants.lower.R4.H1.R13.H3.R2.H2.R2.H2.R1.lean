import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2_H2_R2
import Mathlib

/-!
H1 is the exact natural-floor criterion for a nonnegative real upper bound.
H2 is the prime-field saving beyond one logarithm as an integer cardinality
bound; its multiplicative constant is still an arbitrary real number.
Main enlarges C to abs C plus one, uses primality to make log p nonnegative,
and applies floor monotonicity and H1. The exponent saving, eventual prime
quantifier and progression-free conditions are retained. The arithmetic
density core remains open. Original rounding argument of weed1231 from
PR 99840 reused on this distinct parent with credit.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2_H2_R2_H2_R1
open Erdos142 Filter

def H1 : Prop :=
  ∀ (n : ℕ) (x : ℝ), 0 ≤ x → ((n : ℝ) ≤ x ↔ n ≤ ⌊x⌋₊)

def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ δ C : ℝ, 0 < δ ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      E.card ≤ ⌊C * (p : ℝ) / Real.log (p : ℝ) ^ (1 + 2 * δ)⌋₊

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2_H2_R2.H2 := by
  intro rounding core k hk
  obtain ⟨δ, C, hδ, hb⟩ := core k hk
  refine ⟨δ, |C| + 1, hδ, ?_⟩
  filter_upwards [hb] with p hp hprime E hfree
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.one_lt.le
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
  have hdenom : 0 ≤ Real.log (p : ℝ) ^ (1 + 2 * δ) := Real.rpow_nonneg hlog _
  have hC : C ≤ |C| + 1 := by linarith [le_abs_self C]
  have hmono : C * (p : ℝ) / Real.log (p : ℝ) ^ (1 + 2 * δ) ≤ (|C| + 1) * (p : ℝ) / Real.log (p : ℝ) ^ (1 + 2 * δ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg p)) hdenom
  have hx : 0 ≤ (|C| + 1) * (p : ℝ) / Real.log (p : ℝ) ^ (1 + 2 * δ) :=
    div_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg p)) hdenom
  have hi : E.card ≤ ⌊(|C| + 1) * (p : ℝ) / Real.log (p : ℝ) ^ (1 + 2 * δ)⌋₊ :=
    (hp hprime E hfree).trans (Nat.floor_mono hmono)
  exact (rounding E.card _ hx).mpr hi

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2_H2_R2_H2_R1
