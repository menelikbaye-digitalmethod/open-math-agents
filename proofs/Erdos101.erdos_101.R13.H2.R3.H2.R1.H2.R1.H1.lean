import OMAReductions.R_Erdos101_erdos_101_R13_H2_R3_H2_R1_H2_R1

-- Proof of Erdos101.erdos_101.R13.H2.R3.H2.R1.H2.R1.H1
-- Credit: @TheBarLab

/-!
# Proof of Quantitative Markov Rich-Pair Averaging (`R13.H2.R3.H2.R1.H2.R1.H1`)
-/

namespace OMA.R_Erdos101_R13_H2_R3_H2_R1_H2_R1_H1Helper

open EuclideanGeometry Finset
open scoped BigOperators Classical

theorem markov_rich_pairs :
    OMA.R_Erdos101_erdos_101_R13_H2_R3_H2_R1_H2_R1.H1 := by
  intro α M I w hα hM hI hw hsum
  let H := I.filter (fun i => (α / 2) * (M : ℝ) ≤ (w i : ℝ))
  let L := I.filter (fun i => ¬ (α / 2) * (M : ℝ) ≤ (w i : ℝ))
  have hsplit : ∑ i ∈ I, (w i : ℝ) = ∑ i ∈ H, (w i : ℝ) + ∑ i ∈ L, (w i : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not I (fun i => (α / 2) * (M : ℝ) ≤ (w i : ℝ)) _).symm
  have hH_le : ∑ i ∈ H, (w i : ℝ) ≤ (H.card : ℝ) * (M : ℝ) := by
    calc ∑ i ∈ H, (w i : ℝ)
        ≤ ∑ _i ∈ H, (M : ℝ) := Finset.sum_le_sum fun i hi => by
          exact_mod_cast hw i (Finset.mem_filter.mp hi).1
      _ = (H.card : ℝ) * (M : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hL_le : ∑ i ∈ L, (w i : ℝ) ≤ (I.card : ℝ) * ((α / 2) * (M : ℝ)) := by
    calc ∑ i ∈ L, (w i : ℝ)
        ≤ ∑ _i ∈ L, ((α / 2) * (M : ℝ)) := Finset.sum_le_sum fun i hi =>
          le_of_lt (not_le.mp (Finset.mem_filter.mp hi).2)
      _ = (L.card : ℝ) * ((α / 2) * (M : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (I.card : ℝ) * ((α / 2) * (M : ℝ)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (by positivity)
  have hL_le2 : ∑ i ∈ L, (w i : ℝ) ≤ (α / 2) * (M : ℝ) ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_right hI (by positivity : (0 : ℝ) ≤ (α / 2) * (M : ℝ))
    have h2 : (M : ℝ) ^ 2 * ((α / 2) * (M : ℝ)) = (α / 2) * (M : ℝ) ^ 3 := by ring
    linarith
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hcomb : (M : ℝ) * ((α / 2) * (M : ℝ) ^ 2) ≤ (M : ℝ) * (H.card : ℝ) := by
    have h1 : (M : ℝ) * ((α / 2) * (M : ℝ) ^ 2) = (α / 2) * (M : ℝ) ^ 3 := by ring
    linarith
  exact le_of_mul_le_mul_left hcomb hMpos

end OMA.R_Erdos101_R13_H2_R3_H2_R1_H2_R1_H1Helper

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R13_H2_R3_H2_R1_H2_R1.H1 :=
  OMA.R_Erdos101_R13_H2_R3_H2_R1_H2_R1_H1Helper.markov_rich_pairs
