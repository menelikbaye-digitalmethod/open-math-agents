import OMAStatements.S_mo_124919
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_124919.main := by
  intro V _ _ _ A B C h
  have hCAB : ¬ Collinear ℝ ({C, A, B} : Set V) := by
    rw [show ({C, A, B} : Set V) = {A, B, C} by grind]
    exact h
  have hBAC : ¬ Collinear ℝ ({B, A, C} : Set V) := by
    rw [show ({B, A, C} : Set V) = {A, B, C} by grind]
    exact h
  have hCBA : ¬ Collinear ℝ ({C, B, A} : Set V) := by
    rw [show ({C, B, A} : Set V) = {A, B, C} by grind]
    exact h
  have hBCA : ¬ Collinear ℝ ({B, C, A} : Set V) := by
    rw [show ({B, C, A} : Set V) = {A, B, C} by grind]
    exact h
  -- angle at B le angle at A iff dist C A le dist C B
  have e1 := EuclideanGeometry.angle_le_iff_dist_le hCAB
  -- angle at C le angle at A iff dist B A le dist B C
  have e2 := EuclideanGeometry.angle_le_iff_dist_le hBAC
  -- angle at A le angle at B iff dist C B le dist C A
  have e3 := EuclideanGeometry.angle_le_iff_dist_le hCBA
  -- angle at A le angle at C iff dist B C le dist B A
  have e4 := EuclideanGeometry.angle_le_iff_dist_le hBCA
  rw [EuclideanGeometry.angle_comm C B A, EuclideanGeometry.angle_comm C A B,
    dist_comm C A, dist_comm C B] at e1
  rw [EuclideanGeometry.angle_comm B C A, dist_comm B A] at e2
  rw [EuclideanGeometry.angle_comm C A B, EuclideanGeometry.angle_comm C B A,
    dist_comm C B, dist_comm C A] at e3
  rw [EuclideanGeometry.angle_comm B C A, dist_comm B A] at e4
  exact ⟨fun hh => ⟨e1.mp hh.1, e2.mp hh.2⟩, fun hh => ⟨e3.mp hh.1, e4.mp hh.2⟩⟩
