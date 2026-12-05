import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2
import Mathlib

/-!
H1 bounds a cyclic progression-free set by the integer extremal number,
via the injective translated residue lift into [1,m]. H2 is the remaining
integer polylogarithmic density bound at primes, for every k at least five.
The cardinality bound immediately transfers it to cyclic sets. The same
residue-lift argument is used in our other cyclic-density companion pairs.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R2

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ k m : ℕ, 2 ≤ k → 0 < m → ∀ E : Finset (ZMod m),
    (¬ ∃ a d : ZMod m, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod m) * d ∈ E) →
    E.card ≤ r k m

def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    (r k p : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ 5

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2.H2 := by
  intro hcard hbound k hk
  obtain ⟨C, hC, hb⟩ := hbound k hk
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb] with p hbp hp E hE
  have hle : (E.card : ℝ) ≤ (r k p : ℝ) := by
    exact_mod_cast hcard k p (by omega) hp.pos E hE
  exact hle.trans (hbp hp)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R2
