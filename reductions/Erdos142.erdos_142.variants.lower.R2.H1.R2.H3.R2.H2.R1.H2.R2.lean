import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R1
import Mathlib

/-!
H1 is the exact natural-floor criterion for a nonnegative real upper bound.
H2 retains the anchored length-increment transfer with its original real
m-term premise, and writes only its concluding cardinal bound as the exact
natural-floor inequality. Main uses primality and positivity of the output
constant to establish nonnegativity, then applies H1. All anchoring, ray,
progression, and eventual conditions are preserved. The density transfer
remains open. Original rounding argument of weed1231 from PR 99840 reused
on this distinct parent with credit.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R1_H2_R2
open Filter Real
open scoped BigOperators

def H1 : Prop :=
  ∀ (n : ℕ) (x : ℝ), 0 ≤ x → ((n : ℝ) ≤ x ↔ n ≤ ⌊x⌋₊)

def H2 : Prop :=
  ∀ m : ℕ, 5 ≤ m →
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ E : Finset (ZMod p),
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < m → a + (i : ZMod p) * d ∈ E) →
        (E.card : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ 5) →
    ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ E : Finset (ZMod p), (0 : ZMod p) ∈ E →
        (¬ ∃ d : ZMod p, d ≠ 0 ∧ ∀ j : ℕ, j < m → ((j + 1 : ℕ) : ZMod p) * d ∈ E) →
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < m + 1 → a + (i : ZMod p) * d ∈ E) →
        E.card ≤ ⌊C' * (p : ℝ) / Real.log (p : ℝ) ^ 5⌋₊

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R1.H2 := by
  intro rounding core m hm premise
  obtain ⟨C', hC', hb⟩ := core m hm premise
  refine ⟨C', hC', ?_⟩
  filter_upwards [hb] with p hp hprime E hzero hray hfree
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.one_lt.le
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
  have hx : 0 ≤ C' * (p : ℝ) / Real.log (p : ℝ) ^ 5 :=
    div_nonneg (mul_nonneg hC'.le (Nat.cast_nonneg p)) (pow_nonneg hlog 5)
  exact (rounding E.card _ hx).mpr (hp hprime E hzero hray hfree)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R1_H2_R2
