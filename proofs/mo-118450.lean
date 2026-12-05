import OMAStatements.S_mo_118450
import Mathlib

open OMA.S_mo_118450

theorem OMA.solution : type_of% @OMA.S_mo_118450.main := by
  classical
  let p : Sphere := ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by simp [Metric.mem_sphere, dist_zero_right]⟩
  refine ⟨p, by simp [prescribed, Real.pi_pos], ?_, ?_⟩
  · intro x hx
    simp [prescribed, hx]
  · rintro ⟨D, hp, h⟩
    simp [AngleData.deficit, hp, prescribed] at h
    have hn : 0 ≤ ∑ i : Fin D.corners, (if D.vertex i = p then D.angle i else 0) := by
      apply Finset.sum_nonneg
      intro i _
      split_ifs
      · exact (D.positive i).le
      · exact le_rfl
    linarith [Real.pi_pos]
