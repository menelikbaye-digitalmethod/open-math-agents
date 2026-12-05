import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1_H2_R1
import Mathlib

open EuclideanGeometry
open scoped Classical BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1_H2_R1.H3 := by
  intro c S hS
  rcases S.eq_empty_or_nonempty with rfl | ⟨p0, hp0⟩
  · exact collinear_empty ℝ _
  · rw [collinear_iff_of_mem (p₀ := p0) hp0]
    refine ⟨EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
      fun p hp => ⟨p 0 - p0 0, ?_⟩⟩
    have h1 : p 0 - p 1 = c := hS p hp
    have h2 : p0 0 - p0 1 = c := hS p0 hp0
    have hd : p 0 - p0 0 = p 1 - p0 1 := by linarith
    ext i
    fin_cases i
    · simp
    · simp
      linarith
