import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R1
import Mathlib

/-!
H1 bounds a cyclic progression-free set by the integer extremal number,
via the translated residue lift z.val+1 into [1,m]. H2 retains the integer
four-term extremal bound with denominator log(p)*(log(log(p)))^3.
Cardinality comparison transfers that bound to the cyclic target. The
companion proof reuses our own previously proved residue-lift argument.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R1_H1_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ k m : ℕ, 2 ≤ k → 0 < m → ∀ E : Finset (ZMod m),
    (¬ ∃ a d : ZMod m, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod m) * d ∈ E) →
    E.card ≤ r k m

def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    (r 4 p : ℝ) ≤ C * (p : ℝ) /
      (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ^ 3)

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R1.H1 := by
  intro hcard hbound
  obtain ⟨C, hC, hb⟩ := hbound
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb] with p hbp hp E hE
  have hle : (E.card : ℝ) ≤ (r 4 p : ℝ) := by
    exact_mod_cast hcard 4 p (by omega) hp.pos E hE
  exact hle.trans (hbp hp)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3_H1_R1_H1_R1
