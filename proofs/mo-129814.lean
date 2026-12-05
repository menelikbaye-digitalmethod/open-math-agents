import OMAStatements.S_mo_129814
import Mathlib

open MvPolynomial
open OMA.S_mo_129814

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_129814.main) := by
  intro h
  let Q : MvPolynomial (Fin 3) ℂ := X 0 ^ 2 + X 1 * X 2
  have hp (i : Fin 3) : pderiv i Q = ![2 * X 0, X 2, X 1] i := by
    fin_cases i <;> simp [Q, pow_two, pderiv_mul, pderiv_X] <;> ring
  have hh : Q.IsHomogeneous 2 := by
    exact ((isHomogeneous_X ℂ (0 : Fin 3)).pow 2).add
      ((isHomogeneous_X ℂ (1 : Fin 3)).mul (isHomogeneous_X ℂ (2 : Fin 3)))
  have hs (v : Fin 3 → ℂ) (hv : v ≠ 0) (_ : eval v Q = 0) :
      ∃ i, eval v (pderiv i Q) ≠ 0 := by
    by_contra! hn
    have h0 := hn 0
    have h1 := hn 1
    have h2 := hn 2
    simp [hp] at h0 h1 h2
    apply hv
    funext i
    fin_cases i <;> simp_all
  have hq : eval₂Hom C ![X (0 : Fin 2), X 1, 0] Q = X 0 ^ 2 := by
    simp [Q]
  have H := h Q hh hs
  dsimp only at H
  rw [hq] at H
  obtain ⟨s, hs, h0, h1⟩ := H (pow_ne_zero _ (X_ne_zero _)) ![1, 0] (by
    intro i
    fin_cases i <;> simp [Fin.sum_univ_two, pow_two, pderiv_X] <;> ring)
  have he := congrArg (eval ![0, 1, 1]) (hs 0)
  simp [Q, hp, h0] at he
