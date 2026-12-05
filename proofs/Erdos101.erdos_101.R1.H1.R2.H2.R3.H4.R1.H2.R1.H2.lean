import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R1_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R3.H4.R1.H2.R1.H2
-- Credit: @dogaozden

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R1_H2_R1.H2 := by
  classical
  intro S
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
    ((S ×ˢ S).image (fun pq : ℝ² × ℝ² => (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1)))
  have hu : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 + t * p 1 ≠ q 0 + t * q 1 := by
    intro p hp q hq hpq heq
    by_cases h1 : p 1 = q 1
    · apply hpq
      have h0 : p 0 = q 0 := by rw [h1] at heq; linarith
      ext i
      fin_cases i
      · exact h0
      · exact h1
    · apply ht
      refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
      have hne : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr h1
      show (q 0 - p 0) / (p 1 - q 1) = t
      rw [div_eq_iff hne]
      linear_combination -heq
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset
    ((S ×ˢ S).image (fun pq : ℝ² × ℝ² =>
      (pq.2 1 - pq.1 1) / ((pq.1 0 + t * pq.1 1) - (pq.2 0 + t * pq.2 1))))
  refine ⟨t, s, fun p hp q hq hpq => ⟨hu p hp q hq hpq, ?_⟩⟩
  intro heq
  apply hs
  refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
  have hne : (p 0 + t * p 1) - (q 0 + t * q 1) ≠ 0 := sub_ne_zero.mpr (hu p hp q hq hpq)
  show (q 1 - p 1) / ((p 0 + t * p 1) - (q 0 + t * q 1)) = s
  rw [div_eq_iff hne]
  linear_combination -heq

