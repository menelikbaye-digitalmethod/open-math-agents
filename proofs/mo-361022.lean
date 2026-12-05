import OMAStatements.S_mo_361022
import Mathlib

open Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361022.main) := by
  intro h
  set P : Polynomial ℂ := X ^ 2 - C (1 / 2) * X + C (1 / 4) with hP
  have hdeg : P.natDegree = 2 := by rw [hP]; compute_degree!
  have hc0 : P.coeff 0 = 1 / 4 := by simp [hP]
  have hc1 : P.coeff 1 = -(1 / 2) := by simp [hP]
  have hc2 : P.coeff 2 = 1 := by simp [hP]
  have hne : P ≠ 0 := by
    intro h0
    rw [h0] at hc2
    simp at hc2
  have hroot : ∀ w : ℂ, P.IsRoot w → ‖w‖ = 1 / 2 := by
    intro w hw
    have h1 : w ^ 2 - 1 / 2 * w + 1 / 4 = 0 := by simpa [hP, IsRoot] using hw
    have h3 : w ^ 3 = -1 / 8 := by linear_combination (w + 1 / 2) * h1
    have h4 : ‖w‖ ^ 3 = (1 / 2) ^ 3 := by rw [← norm_pow, h3]; norm_num
    exact (pow_left_inj₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 h4
  have key := h P (1 / 2) hne (by norm_num) (by norm_num) hroot 1 (by simp)
  rw [hdeg] at key
  have hd1 : (derivative P).eval 1 = 3 / 2 := by
    simp [hP]; norm_num
  have hd2 : (derivative (OMA.S_mo_361022.conjRecip P)).eval 1 = 0 := by
    simp only [OMA.S_mo_361022.conjRecip, hdeg, Finset.sum_range_succ, Finset.sum_range_zero,
      hc0, hc1, hc2]
    simp [map_ofNat]
    norm_num
  rw [hd1, hd2] at key
  norm_num at key
