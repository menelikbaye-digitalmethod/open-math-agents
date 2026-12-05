import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R1_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R3.H4.R1.H2.R1.H3: hypothesis H3 of reduction Erdos101.erdos_101.R1.H1.R2.H2.R3.H4.R1.H2.R1
-- Credit: @futurum-dev

/-! Substitute the two linear forms of the double shear into the monomial expansion of F. Each substituted
monomial has total degree at most that of the monomial; evaluation commutes with the substitution; and the
shear is onto, so G = 0 would make F vanish at every point, hence F = 0. -/

open MvPolynomial in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R1_H2_R1.H3 := by
  intro t s d F hF hFd
  let g : Fin 2 → MvPolynomial (Fin 2) ℝ := fun i =>
    if i = 0 then X 0 + C t * X 1 else C s * (X 0 + C t * X 1) + X 1
  have hA : (X 0 + C t * X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le (totalDegree_X (0 : Fin 2)).le
      ((totalDegree_mul _ _).trans (by simp)))
  have hBd : (C s * (X 0 + C t * X 1) + X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le
      ((totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hA))
      (totalDegree_X (1 : Fin 2)).le)
  have hgd : ∀ i, (g i).totalDegree ≤ 1 := by
    intro i
    by_cases hi : i = 0
    · simpa [g, hi] using hA
    · simpa [g, hi] using hBd
  have hg : ∀ (x : Fin 2 → ℝ) (i : Fin 2), eval x (g i) =
      if i = 0 then x 0 + t * x 1 else s * (x 0 + t * x 1) + x 1 := by
    intro x i
    by_cases hi : i = 0
    · simp [g, hi]
    · simp [g, hi]
  have heval : ∀ x : Fin 2 → ℝ,
      eval x (∑ m ∈ F.support, C (F.coeff m) * ∏ i, g i ^ m i) =
        eval (fun i : Fin 2 => if i = 0 then x 0 + t * x 1 else s * (x 0 + t * x 1) + x 1) F := by
    intro x
    rw [eval_eq' (fun i : Fin 2 => if i = 0 then x 0 + t * x 1 else s * (x 0 + t * x 1) + x 1) F]
    simp only [map_sum, map_mul, map_prod, map_pow, eval_C, hg]
  refine ⟨∑ m ∈ F.support, C (F.coeff m) * ∏ i, g i ^ m i, ?_, ?_, ?_⟩
  · intro hG
    apply hF
    apply MvPolynomial.funext
    intro y
    obtain ⟨x, hx0, hx1⟩ : ∃ x : Fin 2 → ℝ,
        x 0 = y 0 - t * (y 1 - s * y 0) ∧ x 1 = y 1 - s * y 0 :=
      ⟨fun i => if i = 0 then y 0 - t * (y 1 - s * y 0) else y 1 - s * y 0,
        if_pos rfl, if_neg (by decide)⟩
    have hy : (fun i : Fin 2 => if i = 0 then x 0 + t * x 1 else s * (x 0 + t * x 1) + x 1) = y := by
      funext i
      revert i
      rw [Fin.forall_fin_two]
      constructor
      · rw [if_pos rfl, hx0, hx1]; ring
      · rw [if_neg (by decide), hx0, hx1]; ring
    have h := heval x
    rw [hG, hy] at h
    rw [← h]
    simp
  · refine (totalDegree_finset_sum _ _).trans (Finset.sup_le ?_)
    intro m hm
    have h1 := totalDegree_mul (C (F.coeff m)) (∏ i, g i ^ m i)
    have h2 := totalDegree_finset_prod Finset.univ (fun i => g i ^ m i)
    have h3 : ∑ i, (g i ^ m i).totalDegree ≤ ∑ i, m i :=
      Finset.sum_le_sum (fun i _ => (totalDegree_pow _ _).trans
        ((Nat.mul_le_mul_left _ (hgd i)).trans (le_of_eq (mul_one _))))
    have h4 : ∑ i, m i ≤ F.totalDegree := by
      have h5 := le_totalDegree hm
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h5
    have h6 := totalDegree_C (σ := Fin 2) (F.coeff m)
    exact h1.trans (by rw [h6, zero_add]; exact h2.trans (h3.trans (h4.trans hFd)))
  · intro p
    exact heval (fun i => p i)
