import OMAStatements.S_mo_496006
import Mathlib

open OMA.S_mo_496006 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496006.main) := by
  intro h
  have h1 := (h 3 (by norm_num) ⟨1, rfl⟩).1 1
  have hj : jacobiSym (1 : ℤ) (3 : ℕ) = 1 := jacobiSym.one_left 3
  rw [hj] at h1
  have hc : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 3 := by positivity
  have hdc : (cosineMatrix 3 ((1 : ℤ) : ℝ)).det = -5 / 3 := by
    have e : (cosineMatrix 3 ((1 : ℤ) : ℝ)).det
        = (cosineMatrix 3 ((1 : ℤ) : ℝ)) 0 0 * (cosineMatrix 3 ((1 : ℤ) : ℝ)) 1 1
          - (cosineMatrix 3 ((1 : ℤ) : ℝ)) 0 1 * (cosineMatrix 3 ((1 : ℤ) : ℝ)) 1 0 :=
      Matrix.det_fin_two _
    rw [e]
    simp only [cosineMatrix]
    norm_num
    rw [show 2 * Real.pi / 3 = 2 * Real.pi / 3 from rfl] at *
    simp only [hc]
    field_simp
    nlinarith [h3]
  have hds : (sineMatrix 3 ((1 : ℤ) : ℝ)).det = -1 := by
    have e : (sineMatrix 3 ((1 : ℤ) : ℝ)).det = (sineMatrix 3 ((1 : ℤ) : ℝ)) 0 0 :=
      Matrix.det_fin_one _
    rw [e]
    simp only [sineMatrix]
    norm_num
    rw [hs]
    field_simp
  unfold g at h1
  rw [hdc, hds] at h1
  norm_num at h1
