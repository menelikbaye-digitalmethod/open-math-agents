import OMAStatements.S_mo_62390
import Mathlib

open OMA.S_mo_62390

private def pairing (A B : Mat 2) : ℂ :=
  4 * (star (A 0 0) * B 0 0 + star (A 0 1) * B 0 1 +
      star (A 1 0) * B 1 0 + star (A 1 1) * B 1 1) -
    star (A 0 0 + A 1 1) * (B 0 0 + B 1 1)

private theorem pairing_pos (A : Mat 2) (hA : A ≠ 0) : 0 < (pairing A A).re := by
  have hformula : (pairing A A).re =
      2 * ((A 0 0).re ^ 2 + (A 0 0).im ^ 2 + (A 1 1).re ^ 2 + (A 1 1).im ^ 2) +
      4 * ((A 0 1).re ^ 2 + (A 0 1).im ^ 2 + (A 1 0).re ^ 2 + (A 1 0).im ^ 2) +
      ((A 0 0).re - (A 1 1).re) ^ 2 + ((A 0 0).im - (A 1 1).im) ^ 2 := by
    norm_num [pairing, Complex.star_def, Complex.sub_re, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  by_contra! hn
  rw [hformula] at hn
  have hparts (x : ℝ) (hx : x ^ 2 ≤ 0) : x = 0 := by
    exact eq_zero_of_mul_self_eq_zero (by simpa only [pow_two] using le_antisymm hx (sq_nonneg x))
  have h00r_nonneg := sq_nonneg (A 0 0).re
  have h00i_nonneg := sq_nonneg (A 0 0).im
  have h01r_nonneg := sq_nonneg (A 0 1).re
  have h01i_nonneg := sq_nonneg (A 0 1).im
  have h10r_nonneg := sq_nonneg (A 1 0).re
  have h10i_nonneg := sq_nonneg (A 1 0).im
  have h11r_nonneg := sq_nonneg (A 1 1).re
  have h11i_nonneg := sq_nonneg (A 1 1).im
  have hdiag_re := sq_nonneg ((A 0 0).re - (A 1 1).re)
  have hdiag_im := sq_nonneg ((A 0 0).im - (A 1 1).im)
  have h00r : (A 0 0).re = 0 := hparts _ (by nlinarith)
  have h00i : (A 0 0).im = 0 := hparts _ (by nlinarith)
  have h01r : (A 0 1).re = 0 := hparts _ (by nlinarith)
  have h01i : (A 0 1).im = 0 := hparts _ (by nlinarith)
  have h10r : (A 1 0).re = 0 := hparts _ (by nlinarith)
  have h10i : (A 1 0).im = 0 := hparts _ (by nlinarith)
  have h11r : (A 1 1).re = 0 := hparts _ (by nlinarith)
  have h11i : (A 1 1).im = 0 := hparts _ (by nlinarith)
  apply hA
  funext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    assumption

private def form : HermitianForm 2 where
  pair := pairing
  add_right := by
    intro A B C
    simp [pairing, Matrix.add_apply]
    ring
  smul_right := by
    intro z A B
    simp [pairing, Matrix.smul_apply, smul_eq_mul]
    ring
  conjugate_symmetry := by
    intro A B
    simp [pairing, star_add, star_sub, star_mul]
    ring
  positive := pairing_pos

private theorem pairing_ne_zero (P Q : Mat 2)
    (hP : P 0 0 + P 1 1 = 1) (hQ : Q 0 0 + Q 1 1 = 1)
    (hdet : P 0 0 * P 1 1 = P 0 1 * P 1 0)
    (h00 : P 0 0 + Q 0 0 = 1) (h01 : P 0 1 + Q 0 1 = 0)
    (h10 : P 1 0 + Q 1 0 = 0) (h11 : P 1 1 + Q 1 1 = 1) :
    pairing P Q ≠ 0 := by
  have hQ00 : Q 0 0 = 1 - P 0 0 := by linear_combination h00
  have hQ01 : Q 0 1 = -P 0 1 := by linear_combination h01
  have hQ10 : Q 1 0 = -P 1 0 := by linear_combination h10
  have hQ11 : Q 1 1 = 1 - P 1 1 := by linear_combination h11
  have hP11 : P 1 1 = 1 - P 0 0 := by linear_combination hP
  have hdetRe := congrArg Complex.re hdet
  rw [hP11] at hdetRe
  norm_num [Complex.mul_re, Complex.sub_re, Complex.sub_im] at hdetRe
  have hformula : (pairing P Q).re =
      -1 - 4 * (((P 0 1).re - (P 1 0).re) ^ 2 +
        ((P 0 1).im + (P 1 0).im) ^ 2 + 4 * (P 0 0).im ^ 2) := by
    unfold pairing
    rw [hP, hQ, hQ00, hQ01, hQ10, hQ11, hP11]
    norm_num [Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
    linear_combination 8 * hdetRe
  intro hzero
  rw [hzero, Complex.zero_re] at hformula
  nlinarith [sq_nonneg ((P 0 1).re - (P 1 0).re),
    sq_nonneg ((P 0 1).im + (P 1 0).im), sq_nonneg (P 0 0).im]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_62390.main) := by
  intro h
  obtain ⟨X, Y, hXY, hYX, horth⟩ := h 2 form
  let P : Mat 2 := Matrix.of fun i j => X 0 i * Y j 0
  let Q : Mat 2 := Matrix.of fun i j => X 1 i * Y j 1
  have hP : P 0 0 + P 1 1 = 1 := by
    have hp := congrArg (fun M : Mat 2 => M 0 0) hXY
    simpa [P, Matrix.mul_apply, Fin.sum_univ_two] using hp
  have hQ : Q 0 0 + Q 1 1 = 1 := by
    have hq := congrArg (fun M : Mat 2 => M 1 1) hXY
    simpa [Q, Matrix.mul_apply, Fin.sum_univ_two] using hq
  have hsum (i j : Fin 2) : P i j + Q i j = (1 : Mat 2) j i := by
    have hp := congrArg (fun M : Mat 2 => M j i) hYX
    simpa [P, Q, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using hp
  have hdet : P 0 0 * P 1 1 = P 0 1 * P 1 0 := by
    simp [P]
    ring
  have hn := pairing_ne_zero P Q hP hQ hdet
    (by simpa [Matrix.one_apply] using hsum 0 0) (by simpa [Matrix.one_apply] using hsum 0 1)
    (by simpa [Matrix.one_apply] using hsum 1 0) (by simpa [Matrix.one_apply] using hsum 1 1)
  exact hn (horth 0 1 (by decide))
