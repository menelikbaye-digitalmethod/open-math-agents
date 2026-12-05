import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R1

open EuclideanGeometry Finset OMA.R_Erdos101_erdos_101_R1
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R1.H1 := by
  intro S A hA
  let V := A.filter fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0
  let e : ℝ² := EuclideanSpace.single 1 1
  have hdir : ∀ L ∈ V, L.direction = ℝ ∙ e := by
    intro L hL
    obtain ⟨hLA, p, _, q, _, hpL, hqL, hpq, h0⟩ := mem_filter.mp hL
    have h1 : p 1 - q 1 ≠ 0 := fun h => hpq (by ext i; fin_cases i <;> simp [h0, sub_eq_zero.mp h])
    have hv : p -ᵥ q = (p 1 - q 1) • e := by ext i; fin_cases i <;> simp [e, h0]
    rw [← line_through (hA L hLA) hpL hqL hpq, direction_affineSpan, vectorSpan_pair, hv,
      Submodule.span_singleton_smul_eq (IsUnit.mk0 _ h1)]
  calc
    4 * V.card = ∑ L ∈ V, (S.filter (· ∈ L)).card := by
      rw [sum_congr rfl fun L hL => four_points (hA L (mem_filter.mp hL).1), sum_const, smul_eq_mul, mul_comm]
    _ = (V.biUnion fun L => S.filter (· ∈ L)).card :=
      (card_biUnion fun L₁ h₁ L₂ h₂ hne => disjoint_left.mpr fun s hs1 hs2 => hne <|
        AffineSubspace.ext_of_direction_eq ((hdir L₁ h₁).trans (hdir L₂ h₂).symm)
          ⟨s, (mem_filter.mp hs1).2, (mem_filter.mp hs2).2⟩).symm
    _ ≤ S.card := card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _)
