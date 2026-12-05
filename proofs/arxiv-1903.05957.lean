import OMAStatements.S_arxiv_1903_05957

/-!
An independently computed Euler-brick-axis counterexample to the literal
real-valued angular-expansion statement. The intended complex-coefficient
question and the usual Atiyah--Sutcliffe conjectures are not refuted here.

The numerical certificate and Lean proof are by d8. Statement credit:
@marcusbuffett, formalization PR #116344. The integer-distance dimensions
are the classical Euler brick (44,117,240), attributed to Halcke (1719).
See the PR body for scope, literature background, and complete credits.
-/

namespace D8Atiyah
open OMA.S_arxiv_1903_05957
open scoped BigOperators
noncomputable section

def points : Fin 4 → Vec3 :=
  ![![0, 0, 0], ![44, 0, 0], ![0, 117, 0], ![0, 0, 240]]

theorem points_injective : Function.Injective points := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp_all [points, funext_iff, Fin.forall_fin_succ]

def config : Configuration 4 := ⟨points, points_injective⟩

def stereoTable : Fin 4 → Fin 4 → ℂ × ℂ :=
  ![![(1, 0), (1, 1), (1, 1 * Complex.I), (0, -1)],
    ![(1, -1), (1, 0), (1, (-44 / 125) + (117 / 125) * Complex.I), ((1 / 61), (-11 / 61))],
    ![(1, -1 * Complex.I), (1, (44 / 125) + (-117 / 125) * Complex.I), (1, 0), ((9 / 89), (-39 / 89) * Complex.I)],
    ![(2, 0), ((121 / 61), (11 / 61)), ((169 / 89), (39 / 89) * Complex.I), (1, 0)]]

theorem stereo_certificate (a b : Fin 4) :
    stereo (direction config a b) = stereoTable a b := by
  fin_cases a <;> fin_cases b <;>
    norm_num [direction, config, points, Fin.sum_univ_succ, stereo, stereoTable, Matrix.cons_val_succ, Matrix.cons_val_two, Matrix.cons_val_three]

private theorem univ4 : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide

def coefficientTable : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![0 + 0 * Complex.I, (1 / 61) + 0 * Complex.I, (9 / 89) + 0 * Complex.I, (40898 / 5429) + 0 * Complex.I],
    ![1 + 0 * Complex.I, (1544 / 7625) + (-117 / 7625) * Complex.I, (-396 / 11125) + (7053 / 11125) * Complex.I, (-3718 / 5429) + (-9438 / 5429) * Complex.I],
    ![-1 + -1 * Complex.I, (1903 / 7625) + (-1404 / 7625) * Complex.I, (-10491 / 11125) + (-2112 / 11125) * Complex.I, 0 + (858 / 5429) * Complex.I],
    ![0 + 1 * Complex.I, (484 / 7625) + (-1287 / 7625) * Complex.I, (1716 / 11125) + (-4563 / 11125) * Complex.I, 0 + 0 * Complex.I]]

private theorem erase_certificate (a : Fin 4) :
    Finset.univ.erase a =
      (![({1, 2, 3} : Finset (Fin 4)), {0, 2, 3}, {0, 1, 3}, {0, 1, 2}] a) := by
  fin_cases a <;> decide

private theorem tripleProd {M : Type*} [CommMonoid M]
    (f : Fin 4 → M) (a b c : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∏ x ∈ ({a, b, c} : Finset (Fin 4)), f x) = f a * f b * f c := by
  rw [Finset.prod_insert (show a ∉ ({b, c} : Finset (Fin 4)) by simp [hab, hac])]
  rw [Finset.prod_insert (show b ∉ ({c} : Finset (Fin 4)) by simp [hbc])]
  simp only [Finset.prod_singleton]
  exact (mul_assoc _ _ _).symm

def others : Fin 4 → Fin 3 → Fin 4 :=
  ![![1, 2, 3], ![0, 2, 3], ![0, 1, 3], ![0, 1, 2]]

private theorem eraseProd {M : Type*} [CommMonoid M]
    (f : Fin 4 → M) (a : Fin 4) :
    (∏ b ∈ Finset.univ.erase a, f b) =
      f (others a 0) * f (others a 1) * f (others a 2) := by
  rw [erase_certificate]
  fin_cases a
  · exact tripleProd f 1 2 3 (by decide) (by decide) (by decide)
  · exact tripleProd f 0 2 3 (by decide) (by decide) (by decide)
  · exact tripleProd f 0 1 3 (by decide) (by decide) (by decide)
  · exact tripleProd f 0 1 2 (by decide) (by decide) (by decide)

private theorem triplePolynomial (a b c d e f : ℂ) :
    (Polynomial.C a * Polynomial.X - Polynomial.C b) *
      (Polynomial.C c * Polynomial.X - Polynomial.C d) *
      (Polynomial.C e * Polynomial.X - Polynomial.C f) =
    Polynomial.C (a*c*e) * Polynomial.X^3 -
      Polynomial.C (a*c*f + a*d*e + b*c*e) * Polynomial.X^2 +
      Polynomial.C (a*d*f + b*c*f + b*d*e) * Polynomial.X -
      Polynomial.C (b*d*f) := by
  simp only [map_mul, map_add]
  ring

set_option maxHeartbeats 600000 in
private theorem coefficients0_certificate (i : Fin 4) :
    (∏ b ∈ Finset.univ.erase (0 : Fin 4), linearFactor (stereoTable 0 b)).coeff
      (3 - (i : ℕ)) = coefficientTable i 0 := by
  rw [eraseProd]
  simp only [linearFactor]
  rw [triplePolynomial]
  fin_cases i <;>
    norm_num only [Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C, Polynomial.coeff_one, Polynomial.coeff_zero] <;>
    norm_num [others, stereoTable, coefficientTable,
      Matrix.cons_val_two, Matrix.cons_val_three, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_sub,
      Polynomial.coeff_add] <;>
    apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im]


set_option maxHeartbeats 600000 in
private theorem coefficients1_certificate (i : Fin 4) :
    (∏ b ∈ Finset.univ.erase (1 : Fin 4), linearFactor (stereoTable 1 b)).coeff
      (3 - (i : ℕ)) = coefficientTable i 1 := by
  rw [eraseProd]
  simp only [linearFactor]
  rw [triplePolynomial]
  fin_cases i <;>
    norm_num only [Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C, Polynomial.coeff_one, Polynomial.coeff_zero] <;>
    norm_num [others, stereoTable, coefficientTable,
      Matrix.cons_val_two, Matrix.cons_val_three, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_sub,
      Polynomial.coeff_add] <;>
    apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im]


set_option maxHeartbeats 600000 in
private theorem coefficients2_certificate (i : Fin 4) :
    (∏ b ∈ Finset.univ.erase (2 : Fin 4), linearFactor (stereoTable 2 b)).coeff
      (3 - (i : ℕ)) = coefficientTable i 2 := by
  rw [eraseProd]
  simp only [linearFactor]
  rw [triplePolynomial]
  fin_cases i <;>
    norm_num only [Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C, Polynomial.coeff_one, Polynomial.coeff_zero] <;>
    norm_num [others, stereoTable, coefficientTable,
      Matrix.cons_val_two, Matrix.cons_val_three, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_sub,
      Polynomial.coeff_add] <;>
    apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im]


set_option maxHeartbeats 600000 in
private theorem coefficients3_certificate (i : Fin 4) :
    (∏ b ∈ Finset.univ.erase (3 : Fin 4), linearFactor (stereoTable 3 b)).coeff
      (3 - (i : ℕ)) = coefficientTable i 3 := by
  rw [eraseProd]
  simp only [linearFactor]
  rw [triplePolynomial]
  fin_cases i <;>
    norm_num only [Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C, Polynomial.coeff_one, Polynomial.coeff_zero] <;>
    norm_num [others, stereoTable, coefficientTable,
      Matrix.cons_val_two, Matrix.cons_val_three, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_sub,
      Polynomial.coeff_add] <;>
    apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im]


theorem coefficients_certificate (i a : Fin 4) :
    (∏ b ∈ Finset.univ.erase a, linearFactor (stereoTable a b)).coeff
      (3 - (i : ℕ)) = coefficientTable i a := by
  fin_cases a
  · exact coefficients0_certificate i
  · exact coefficients1_certificate i
  · exact coefficients2_certificate i
  · exact coefficients3_certificate i

private theorem minor0_certificate :
    Matrix.submatrix coefficientTable Fin.succ (0 : Fin 4).succAbove =
      Matrix.of ![![(1544 / 7625) + (-117 / 7625) * Complex.I, (-396 / 11125) + (7053 / 11125) * Complex.I, (-3718 / 5429) + (-9438 / 5429) * Complex.I],
    ![(1903 / 7625) + (-1404 / 7625) * Complex.I, (-10491 / 11125) + (-2112 / 11125) * Complex.I, 0 + (858 / 5429) * Complex.I],
    ![(484 / 7625) + (-1287 / 7625) * Complex.I, (1716 / 11125) + (-4563 / 11125) * Complex.I, 0 + 0 * Complex.I]] := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem minor1_certificate :
    Matrix.submatrix coefficientTable Fin.succ (1 : Fin 4).succAbove =
      Matrix.of ![![1 + 0 * Complex.I, (-396 / 11125) + (7053 / 11125) * Complex.I, (-3718 / 5429) + (-9438 / 5429) * Complex.I],
    ![-1 + -1 * Complex.I, (-10491 / 11125) + (-2112 / 11125) * Complex.I, 0 + (858 / 5429) * Complex.I],
    ![0 + 1 * Complex.I, (1716 / 11125) + (-4563 / 11125) * Complex.I, 0 + 0 * Complex.I]] := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem minor2_certificate :
    Matrix.submatrix coefficientTable Fin.succ (2 : Fin 4).succAbove =
      Matrix.of ![![1 + 0 * Complex.I, (1544 / 7625) + (-117 / 7625) * Complex.I, (-3718 / 5429) + (-9438 / 5429) * Complex.I],
    ![-1 + -1 * Complex.I, (1903 / 7625) + (-1404 / 7625) * Complex.I, 0 + (858 / 5429) * Complex.I],
    ![0 + 1 * Complex.I, (484 / 7625) + (-1287 / 7625) * Complex.I, 0 + 0 * Complex.I]] := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem minor3_certificate :
    Matrix.submatrix coefficientTable Fin.succ (3 : Fin 4).succAbove =
      Matrix.of ![![1 + 0 * Complex.I, (1544 / 7625) + (-117 / 7625) * Complex.I, (-396 / 11125) + (7053 / 11125) * Complex.I],
    ![-1 + -1 * Complex.I, (1903 / 7625) + (-1404 / 7625) * Complex.I, (-10491 / 11125) + (-2112 / 11125) * Complex.I],
    ![0 + 1 * Complex.I, (484 / 7625) + (-1287 / 7625) * Complex.I, (1716 / 11125) + (-4563 / 11125) * Complex.I]] := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

set_option maxHeartbeats 600000 in
theorem determinant_certificate : Matrix.det coefficientTable =
    (-1045454855016 / 460531890625) + (2779685282088 / 460531890625) * Complex.I := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ]
  erw [minor0_certificate, minor1_certificate, minor2_certificate, minor3_certificate]
  norm_num [Matrix.det_fin_three, coefficientTable,
    Matrix.cons_val_two, Matrix.cons_val_three] <;>
    apply Complex.ext <;> norm_num [Polynomial.coeff_X, Polynomial.coeff_one, Complex.mul_re, Complex.mul_im]

private theorem pairs4 (f : Fin 4 → Fin 4 → ℂ) :
    (∏ a : Fin 4, ∏ b ∈ Finset.univ.filter (a < ·), f a b) =
      f 0 1 * f 0 2 * f 0 3 * f 1 2 * f 1 3 * f 2 3 := by
  have hf (a : Fin 4) : Finset.univ.filter (a < ·) =
      (![({1, 2, 3} : Finset (Fin 4)), {2, 3}, {3}, ∅] a) := by
    fin_cases a <;> decide
  simp_rw [hf]
  norm_num [Fin.prod_univ_succ, Finset.prod_insert, Finset.prod_singleton,
    Matrix.cons_val_two, Matrix.cons_val_three]
  rw [Finset.prod_insert (show (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)) by decide)]
  rw [Finset.prod_insert (show (2 : Fin 4) ∉ ({3} : Finset (Fin 4)) by decide)]
  rw [Finset.prod_insert (show (2 : Fin 4) ∉ ({3} : Finset (Fin 4)) by decide)]
  simp only [Finset.prod_singleton]
  ring

theorem denominator_certificate :
    (∏ a : Fin 4, ∏ b ∈ Finset.univ.filter (a < ·),
      bracket (stereoTable a b) (stereoTable b a)) =
    (-1208064 / 678625) + (3212352 / 678625) * Complex.I := by
  rw [pairs4]
  norm_num [bracket, stereoTable,
    Matrix.cons_val_two, Matrix.cons_val_three] <;>
  apply Complex.ext <;> norm_num [Polynomial.coeff_X, Polynomial.coeff_one, Complex.mul_re, Complex.mul_im]

theorem value_certificate : atiyahSutcliffe config =
    (6922577 / 5429000 : ℂ) + (9 / 217160 : ℂ) * Complex.I := by
  unfold atiyahSutcliffe
  simp_rw [stereo_certificate]
  unfold normalizedDet
  have hc : (fun i a : Fin 4 =>
      (∏ b ∈ Finset.univ.erase a, linearFactor (stereoTable a b)).coeff
        (4 - 1 - (i : ℕ))) = coefficientTable := by
    funext i a
    exact coefficients_certificate i a
  dsimp only
  rw [hc, determinant_certificate, denominator_certificate]
  apply Complex.ext <;>
    norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im]

theorem literal_disproof : ¬ (∀ n : ℕ, 2 ≤ n →
    ∃ terms : List (ℚ × List (AngularFactor n)),
      ∀ x : Configuration n, atiyahSutcliffe x = (angularSum terms x : ℂ)) := by
  intro h
  obtain ⟨terms, ht⟩ := h 4 (by decide)
  have hi := congrArg Complex.im (ht config)
  rw [value_certificate] at hi
  norm_num at hi

end
end D8Atiyah

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1903_05957.main) :=
  D8Atiyah.literal_disproof
