import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R1
import Mathlib

/-!
H1 bounds cyclic progression-free sets by the integer extremal number,
using the cardinality-preserving translated residue lift into [1,m].
H2 is the remaining integer extremal bound at primes for every k at least
five, with denominator log(p)*(log(log(p)))^3. Applying H1 transfers it
to the cyclic target. Our residue-lift proof is credited in the companion.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R1_H2_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ k m : ℕ, 2 ≤ k → 0 < m → ∀ E : Finset (ZMod m),
    (¬ ∃ a d : ZMod m, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod m) * d ∈ E) →
    E.card ≤ r k m

def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    (r k p : ℝ) ≤ C * (p : ℝ) /
      (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ^ 3)

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R1.H2 := by
  intro hcard hbound k hk
  obtain ⟨C, hC, hb⟩ := hbound k hk
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb] with p hbp hp E hE
  have hle : (E.card : ℝ) ≤ (r k p : ℝ) := by
    exact_mod_cast hcard k p (by omega) hp.pos E hE
  exact hle.trans (hbp hp)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R1_H2_R1
