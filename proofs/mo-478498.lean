import OMAStatements.S_mo_478498
import Mathlib

open MvPolynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478498.main) := fun h => by
  set P : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 * p 1 < 1} with hP
  set Q : Set (EuclideanSpace ℝ (Fin 2)) := {p | (1 - p 0) * p 1 < 1} with hQ
  have hPs : OMA.S_mo_478498.IsSemialgebraic P := by
    refine ⟨1, fun _ => [], fun _ => [1 - X 0 * X 1], ?_⟩
    ext p
    simp [hP]
  have hQs : OMA.S_mo_478498.IsSemialgebraic Q := by
    refine ⟨1, fun _ => [], fun _ => [1 - (1 - X 0) * X 1], ?_⟩
    ext p
    simp [hQ]
  have hne : (P ∩ Q).Nonempty := ⟨0, by simp [hP, hQ]⟩
  obtain ⟨C, hC, θ, hθ, hx⟩ := h 2 P Q hPs hQs hne
  set M : ℝ := (C + 1) ^ θ⁻¹ with hM
  have hM0 : 0 ≤ M := Real.rpow_nonneg (by linarith) _
  have hMθ : M ^ θ = C + 1 := Real.rpow_inv_rpow (by linarith) hθ.ne'
  set x : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, M + 2] with hxdef
  have h1 : Metric.infDist x P ≤ 1 := by
    refine (Metric.infDist_le_dist_of_mem (y := !₂[0, M + 2]) ?_).trans ?_
    · simp [hP]
    · rw [EuclideanSpace.dist_eq]
      simp [hxdef, Fin.sum_univ_two]
      norm_num
  have h2 : Metric.infDist x Q ≤ 1 := by
    refine (Metric.infDist_le_dist_of_mem (y := !₂[1, M + 2]) ?_).trans ?_
    · simp [hQ]
    · rw [EuclideanSpace.dist_eq]
      simp [hxdef, Fin.sum_univ_two]
      norm_num [Real.dist_eq]
  have h3 : M ≤ Metric.infDist x (P ∩ Q) := by
    rw [Metric.le_infDist hne]
    intro y hy
    have hy1 : y 1 < 2 := by
      obtain ⟨hyP, hyQ⟩ := hy
      have hyP' : y 0 * y 1 < 1 := hyP
      have hyQ' : (1 - y 0) * y 1 < 1 := hyQ
      nlinarith
    have hd := PiLp.dist_apply_le x y 1
    rw [Real.dist_eq] at hd
    have hx1 : x 1 = M + 2 := by simp [hxdef]
    rw [hx1] at hd
    have := le_abs_self (M + 2 - y 1)
    linarith
  have h5 : M ^ θ ≤ Metric.infDist x (P ∩ Q) ^ θ := Real.rpow_le_rpow hM0 h3 hθ.le
  have h6 : max (Metric.infDist x P) (Metric.infDist x Q) ≤ 1 := max_le h1 h2
  have h7 := mul_le_of_le_one_right hC.le h6
  linarith [hx x]
