import OMAStatements.S_mo_408357

open Submodule

theorem OMA.solution : type_of% @OMA.S_mo_408357.main := by
  intro H _ _ _ P Q hP _
  obtain ⟨_, hPA⟩ := isStarProjection_iff_eq_starProjection_range.mp hP
  have hPorth (y : H) : y - P y ∈ P.rangeᗮ := by
    rw [DFunLike.congr_fun hPA y]; exact sub_starProjection_mem_orthogonal y
  ext x
  simp only [OMA.S_mo_408357.join, OMA.S_mo_408357.rangeProj, add_apply]
  set K := (P.range ⊔ Q.range).topologicalClosure
  set N := ((1 - P) * Q).range.topologicalClosure
  have hNA : N ≤ P.rangeᗮ := topologicalClosure_minimal _
    (by rintro _ ⟨z, rfl⟩; simpa using hPorth (Q z)) (isClosed_orthogonal _)
  have hNK : N ≤ K := topologicalClosure_mono <| by
    rintro _ ⟨z, rfl⟩
    change Q z - P (Q z) ∈ P.range ⊔ Q.range
    exact sub_mem (mem_sup_right ⟨z, rfl⟩) (mem_sup_left ⟨Q z, rfl⟩)
  have hKN (w : H) (hw : w ∈ K) : w - P w ∈ N := by
    rw [← SetLike.mem_coe, topologicalClosure_coe] at hw ⊢
    refine map_mem_closure (f := fun y : H => y - P y) (continuous_id.sub P.continuous) hw
      (t := (((1 - P) * Q).range : Set H)) ?_
    rintro _ hy
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ := mem_sup.1 hy
    exact ⟨b, by simp; rw [show P (P a) = P a from DFunLike.congr_fun hP.1 a]; abel⟩
  refine eq_starProjection_of_mem_of_inner_eq_zero
    (K.add_mem (le_topologicalClosure _ (mem_sup_left (LinearMap.mem_range_self _ x)))
      (hNK (starProjection_apply_mem N x)))
    fun w hw => ?_
  have e1 := inner_left_of_mem_orthogonal (LinearMap.mem_range_self _ w) (hPorth x)
  have e2 := inner_left_of_mem_orthogonal (LinearMap.mem_range_self _ w) (hNA (starProjection_apply_mem N x))
  have e3 := inner_left_of_mem_orthogonal (hKN w hw) (sub_starProjection_mem_orthogonal x)
  have e4 := inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ x) (hPorth w)
  have hw2 : w = P w + (w - P w) := by abel
  rw [hw2, inner_add_right]
  simp only [inner_sub_left, inner_add_left] at e1 e3 ⊢
  linear_combination e1 - e2 + e3 - e4
