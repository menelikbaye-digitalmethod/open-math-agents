import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3
import Mathlib

/-!
# Apex Extraction, Four-Anchor Distinctness, and Cauchy-Schwarz Bounds for `Erdos101.R3.H2.R3.H2`
-/

-- Credit: @DPS0340

namespace Scratch101R3H2R3H2

open EuclideanGeometry Finset
open scoped BigOperators Classical

theorem h1_four_anchors_distinct :
    ∀ (B : Finset ℝ²) (p a b c₁ d : ℝ²),
      p ∉ B → a ∈ B → b ∈ B → c₁ ∈ B → d ∈ B →
      a ≠ b → c₁ ≠ d → line[ℝ, a, b] ≠ line[ℝ, c₁, d] →
      p ∈ line[ℝ, a, b] → p ∈ line[ℝ, c₁, d] →
      ({a, b, c₁, d} : Finset ℝ²).card = 4 := by
  intro B p a b c₁ d hpB ha hb hc₁ hd hab hcd hline hpab hpcd
  have hpa : p ≠ a := fun h => hpB (h ▸ ha)
  have hpb : p ≠ b := fun h => hpB (h ▸ hb)
  have hpc : p ≠ c₁ := fun h => hpB (h ▸ hc₁)
  have hpd : p ≠ d := fun h => hpB (h ▸ hd)
  have hline_ap : line[ℝ, a, p] = line[ℝ, a, b] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ a b) hpab hpa.symm
  have hline_bp : line[ℝ, b, p] = line[ℝ, a, b] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ a b) hpab hpb.symm
  have hac : a ≠ c₁ := fun h => by
    subst h
    have hcp : line[ℝ, a, p] = line[ℝ, a, d] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ a d) hpcd hpa.symm
    exact hline (hline_ap.symm.trans hcp)
  have had : a ≠ d := fun h => by
    subst h
    have hdp : line[ℝ, a, p] = line[ℝ, c₁, a] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ c₁ a) hpcd hpa.symm
    exact hline (hline_ap.symm.trans hdp)
  have hbc : b ≠ c₁ := fun h => by
    subst h
    have hcp : line[ℝ, b, p] = line[ℝ, b, d] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ b d) hpcd hpb.symm
    exact hline (hline_bp.symm.trans hcp)
  have hbd : b ≠ d := fun h => by
    subst h
    have hdp : line[ℝ, b, p] = line[ℝ, c₁, b] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ c₁ b) hpcd hpb.symm
    exact hline (hline_bp.symm.trans hdp)
  simp [hab, hac, had, hbc, hbd, hcd]

end Scratch101R3H2R3H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3.H1 := Scratch101R3H2R3H2.h1_four_anchors_distinct
