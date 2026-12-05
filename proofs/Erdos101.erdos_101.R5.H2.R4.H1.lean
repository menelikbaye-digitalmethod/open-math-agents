import OMAReductions.R_Erdos101_erdos_101_R5_H2_R4
import Mathlib

/-! Classify each point by its barycentric sign chamber, then apply the finite fiber pigeonhole principle. -/

-- First proof: @futurum-dev (#50308).
open EuclideanGeometry Finset OMA.R_Erdos101_erdos_101_R5_H2_R4 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R4.H1 := by
  classical
  intro η _ V W _ q1 q2 q3 hnc hW hsize
  choose b1 b2 b3 hsum hrec huniq using fun p => bary_exists_unique hnc p
  let s1 : Fin 7 → ℝ := ![1, 1, 1, 1, -1, -1, -1]
  let s2 : Fin 7 → ℝ := ![1, 1, -1, -1, 1, 1, -1]
  let s3 : Fin 7 → ℝ := ![1, -1, 1, -1, 1, -1, 1]
  let chamber p : Fin 7 :=
    if 0 < b1 p then
      if 0 < b2 p then if 0 < b3 p then 0 else 1 else if 0 < b3 p then 2 else 3
    else if 0 < b2 p then if 0 < b3 p then 4 else 5 else 6
  have hsign p (hp : p ∈ W) :
      0 < s1 (chamber p) * b1 p ∧ 0 < s2 (chamber p) * b2 p ∧ 0 < s3 (chamber p) * b3 p := by
    obtain ⟨h12, h23, h31⟩ := hW p hp
    obtain ⟨n1, n2, n3⟩ := bary_ne_zero_of_not_mem_sides (hsum p) (hrec p) h12 h23 h31
    rcases lt_or_gt_of_ne n1 with h1 | h1 <;>
      rcases lt_or_gt_of_ne n2 with h2 | h2 <;>
      rcases lt_or_gt_of_ne n3 with h3 | h3 <;>
      simp [chamber, s1, s2, s3, h1, h2, h3, h1.not_gt, h2.not_gt, h3.not_gt] <;>
      linarith [hsum p]
  obtain ⟨i, _, hi⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := W) (t := univ) (f := chamber) (b := (η / 7) * (V.card : ℝ))
    (fun _ _ => mem_univ _) univ_nonempty (by
      simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      linarith)
  refine ⟨s1 i, s2 i, s3 i, ?_, ?_, ?_, ?_, _, filter_subset _ _, hi, ?_⟩
  · fin_cases i <;> simp [s1]
  · fin_cases i <;> simp [s2]
  · fin_cases i <;> simp [s3]
  · fin_cases i <;> norm_num [s1, s2, s3]
  · intro p hp
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    have h := hsign p hp
    rw [he] at h
    exact ⟨b1 p, b2 p, b3 p, hsum p, hrec p, h⟩
