import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H2_R3

/-!
# Scratch proofs for Erdos101.R1.H1.R1.H2.R1.H2.{R2, R3} H1 and H2
-/

namespace ScratchR1H1R1H2R1H2

open EuclideanGeometry MvPolynomial
open scoped Classical





theorem r3_h1 :
    ∀ F : MvPolynomial (Fin 2) ℝ, ∀ p q v1 v2 w : ℝ²,
      eval (fun i => p i) F ≠ 0 → eval (fun i => q i) F ≠ 0 → p ≠ q →
      eval (fun i => v1 i) F = 0 → eval (fun i => v2 i) F = 0 → eval (fun i => w i) F = 0 →
      w ≠ v1 → w ≠ v2 → w ∉ line[ℝ, p, q] →
      w ∈ line[ℝ, p, v1] → w ∈ line[ℝ, q, v2] →
      v1 ≠ v2 ∧ v1 ∉ line[ℝ, p, q] ∧ v2 ∉ line[ℝ, p, q] := by
  intro F p q v1 v2 w hpF hqF hpq hv1F hv2F hwF hwv1 hwv2 hwnot hwp hwq
  have hpv1 : p ≠ v1 := fun h => hpF (h ▸ hv1F)
  have hqv2 : q ≠ v2 := fun h => hqF (h ▸ hv2F)
  have hv1not : v1 ∉ line[ℝ, p, q] := by
    intro hv1
    have hEq : line[ℝ, p, v1] = line[ℝ, p, q] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ p q) hv1 hpv1
    exact hwnot (hEq ▸ hwp)
  have hv2not : v2 ∉ line[ℝ, p, q] := by
    intro hv2
    have hEq : line[ℝ, q, v2] = line[ℝ, p, q] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ p q) hv2 hqv2
    exact hwnot (hEq ▸ hwq)
  have hv12 : v1 ≠ v2 := by
    intro heq
    subst heq
    have h1 : line[ℝ, w, v1] = line[ℝ, p, v1] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hwp (right_mem_affineSpan_pair ℝ p v1) hwv1
    have h2 : line[ℝ, w, v1] = line[ℝ, q, v1] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hwq (right_mem_affineSpan_pair ℝ q v1) hwv1
    have hL : line[ℝ, p, v1] = line[ℝ, q, v1] := h1.symm.trans h2
    have hqL : q ∈ line[ℝ, p, v1] := hL ▸ left_mem_affineSpan_pair ℝ q v1
    have hpqL : line[ℝ, p, q] = line[ℝ, p, v1] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ p v1) hqL hpq
    exact hwnot (hpqL.symm ▸ hwp)
  exact ⟨hv12, hv1not, hv2not⟩


end ScratchR1H1R1H2R1H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H2_R3.H1 := ScratchR1H1R1H2R1H2.r3_h1
