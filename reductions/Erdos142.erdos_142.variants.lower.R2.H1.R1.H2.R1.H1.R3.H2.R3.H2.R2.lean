import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H2_R3
import Mathlib

/-!
H1 is the exact natural-floor criterion for a nonnegative real upper bound.
H2 retains the eventual prime-cyclic quasipolynomial estimate for k at least
five as the corresponding integer cardinality bound. Main uses H1 and
nonnegativity of the prime size times the exponential. Constants, prime and
progression-free conditions, and eventual quantification are preserved.
The density estimate remains open. Original rounding argument of weed1231
from PR 99840 reused on this distinct parent with credit.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H2_R3_H2_R2
open Filter Real
open scoped Topology

def H1 : Prop :=
  ∀ (n : ℕ) (x : ℝ), 0 ≤ x → ((n : ℝ) ≤ x ↔ n ≤ ⌊x⌋₊)

def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      E.card ≤ ⌊(p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A)⌋₊

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H2_R3.H2 := by
  intro rounding core k hk
  obtain ⟨A, c, hA, hc, hb⟩ := core k hk
  refine ⟨A, c, hA, hc, ?_⟩
  filter_upwards [hb] with p hp hprime E hfree
  have hx : 0 ≤ (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) :=
    mul_nonneg (Nat.cast_nonneg p) (Real.exp_pos _).le
  exact (rounding E.card _ hx).mpr (hp hprime E hfree)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H2_R3_H2_R2
