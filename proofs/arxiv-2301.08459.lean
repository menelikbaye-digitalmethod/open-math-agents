import OMAStatements.S_arxiv_2301_08459
import Mathlib

-- Problem arxiv-2301.08459: the Koiran-Skomra question has a negative answer: a homogeneous polynomial f of
-- degree d >= 3 in n >= 2 variables whose Hessian determinant is alpha (x_1 ... x_n)^(d-2), alpha != 0, need
-- not be a combination of the powers x_i^d.
-- Upstream: statements/arxiv-2301.08459.lean (declaration OMA.S_arxiv_2301_08459.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Counterexample: n = 2, d = 4, f = x^2 y^2. Its second derivatives are f_xx = 2 y^2, f_xy = 4 x y,
-- f_yy = 2 x^2, so the Hessian determinant is 4 x^2 y^2 - 16 x^2 y^2 = -12 (x y)^2. If f = c0 x^4 + c1 y^4,
-- evaluating at (1, 0), (0, 1), (1, 1) gives c0 = 0, c1 = 0 and c0 + c1 = 1, a contradiction.

open MvPolynomial OMA.S_arxiv_2301_08459

private noncomputable def f0 : MvPolynomial (Fin 2) ℂ := X 0 ^ 2 * X 1 ^ 2

private theorem d0 : pderiv (0 : Fin 2) f0 = 2 * X 0 * X 1 ^ 2 := by
  simp [f0, pderiv_X]
  try ring

private theorem d1 : pderiv (1 : Fin 2) f0 = 2 * X 0 ^ 2 * X 1 := by
  simp [f0, pderiv_X]
  try ring

private theorem pd2 (i : Fin 2) : pderiv i (2 : MvPolynomial (Fin 2) ℂ) = 0 := by
  rw [show (2 : MvPolynomial (Fin 2) ℂ) = C 2 from (map_ofNat C 2).symm, pderiv_C]

private theorem d00 : pderiv (0 : Fin 2) (pderiv (0 : Fin 2) f0) = 2 * X 1 ^ 2 := by
  rw [d0]
  simp [pderiv_X, pd2]
  try ring

private theorem d01 : pderiv (0 : Fin 2) (pderiv (1 : Fin 2) f0) = 4 * X 0 * X 1 := by
  rw [d1]
  simp [pderiv_X, pd2]
  try ring

private theorem d10 : pderiv (1 : Fin 2) (pderiv (0 : Fin 2) f0) = 4 * X 0 * X 1 := by
  rw [d0]
  simp [pderiv_X, pd2]
  try ring

private theorem d11 : pderiv (1 : Fin 2) (pderiv (1 : Fin 2) f0) = 2 * X 0 ^ 2 := by
  rw [d1]
  simp [pderiv_X, pd2]
  try ring

private theorem hhom : f0.IsHomogeneous 4 :=
  ((isHomogeneous_X ℂ (0 : Fin 2)).pow 2).mul ((isHomogeneous_X ℂ (1 : Fin 2)).pow 2)

private theorem hhess : hessianDet f0 = C (-12 : ℂ) * (∏ i, X i) ^ (4 - 2) := by
  unfold hessianDet
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply]
  rw [d00, d11, d01, d10, Fin.prod_univ_two]
  have hC : (C (-12 : ℂ) : MvPolynomial (Fin 2) ℂ) = -12 := by rw [map_neg, map_ofNat]
  have e42 : (4 - 2 : ℕ) = 2 := rfl
  rw [hC, e42]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_08459.main := by
  intro h
  obtain ⟨c, hc⟩ := h 2 4 (by norm_num) (by norm_num) f0 hhom (-12) (by norm_num) hhess
  have v11 : eval (![1, 1] : Fin 2 → ℂ) f0 = 1 := by simp [f0]
  have v10 : eval (![1, 0] : Fin 2 → ℂ) f0 = 0 := by simp [f0]
  have v01 : eval (![0, 1] : Fin 2 → ℂ) f0 = 0 := by simp [f0]
  have w11 : eval (![1, 1] : Fin 2 → ℂ) (∑ i, C (c i) * X i ^ 4) = c 0 + c 1 := by
    simp [Fin.sum_univ_two]
  have w10 : eval (![1, 0] : Fin 2 → ℂ) (∑ i, C (c i) * X i ^ 4) = c 0 := by
    simp [Fin.sum_univ_two]
  have w01 : eval (![0, 1] : Fin 2 → ℂ) (∑ i, C (c i) * X i ^ 4) = c 1 := by
    simp [Fin.sum_univ_two]
  have k11 : (1 : ℂ) = c 0 + c 1 := v11.symm.trans ((congrArg (eval ![1, 1]) hc).trans w11)
  have k10 : (0 : ℂ) = c 0 := v10.symm.trans ((congrArg (eval ![1, 0]) hc).trans w10)
  have k01 : (0 : ℂ) = c 1 := v01.symm.trans ((congrArg (eval ![0, 1]) hc).trans w01)
  exact one_ne_zero (α := ℂ) (by linear_combination k11 - k10 - k01)
