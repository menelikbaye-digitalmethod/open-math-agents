import OMAStatements.S_arxiv_2309_16978

namespace Arxiv230916978

open Matrix Polynomial OMA.S_arxiv_2309_16978

/-! ## Section 0: Finite field preliminaries -/

section BasicField

variable {K : Type*} [Field K]

lemma two_ne_zero (hchar : 3 < ringChar K) : (2 : K) ≠ 0 := fun h => by
  have := Nat.le_of_dvd (by decide) ((ringChar.spec K 2).1 (by exact_mod_cast h)); omega

lemma three_ne_zero (hchar : 3 < ringChar K) : (3 : K) ≠ 0 := fun h => by
  have := Nat.le_of_dvd (by decide) ((ringChar.spec K 3).1 (by exact_mod_cast h)); omega

lemma four_ne_zero (hchar : 3 < ringChar K) : (4 : K) ≠ 0 := by
  rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero (two_ne_zero hchar) (two_ne_zero hchar)

lemma six_ne_zero (hchar : 3 < ringChar K) : (6 : K) ≠ 0 := by
  rw [show (6 : K) = 2 * 3 by norm_num]; exact mul_ne_zero (two_ne_zero hchar) (three_ne_zero hchar)

lemma fiftyfour_ne_zero (hchar : 3 < ringChar K) : (54 : K) ≠ 0 := by
  rw [show (54 : K) = 6 * 3 ^ 2 by norm_num]
  exact mul_ne_zero (six_ne_zero hchar) (pow_ne_zero 2 (three_ne_zero hchar))

variable [Fintype K]

lemma card_ge_five (hchar : 3 < ringChar K) : 5 ≤ Fintype.card K := by
  have := FiniteField.odd_card_of_char_ne_two (F := K) (by omega)
  have := Nat.le_of_dvd Fintype.card_pos ((ringChar.spec K _).1 (Nat.cast_card_eq_zero K))
  omega

lemma exists_nonsquare (hchar : 3 < ringChar K) :
    ∃ η : K, η ≠ 0 ∧ ¬ IsSquare η ∧ ¬ IsSquare η⁻¹ := by
  obtain ⟨η, hη⟩ := FiniteField.exists_nonsquare (F := K) (by omega)
  exact ⟨η, by rintro rfl; exact hη ⟨0, by simp⟩, hη, fun h => hη (by simpa using h.inv)⟩

lemma isSquare_cube_mul_nonsquare {η x : K}
    (hη0 : η ≠ 0) (hη : ¬ IsSquare η) (hx : x ≠ 0) :
    IsSquare (η ^ 3 * x) ↔ ¬ IsSquare x := by
  classical
  rw [← quadraticChar_neg_one_iff_not_isSquare] at hη ⊢
  rw [← quadraticChar_one_iff_isSquare (by positivity), map_mul, map_pow, hη]
  constructor <;> intro h <;> linear_combination -h

lemma exists_sum_sq (hchar : 3 < ringChar K) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (t : K) :
    ∃ x y : K, a * x ^ 2 + b * y ^ 2 = t := by
  obtain ⟨x, y, h⟩ := FiniteField.exists_root_sum_quadratic (g := C b * X ^ 2 - C t)
    (degree_C_mul_X_pow 2 ha)
    (by rw [degree_sub_C] <;> rw [degree_C_mul_X_pow 2 hb] <;> decide)
    (FiniteField.odd_card_of_char_ne_two (F := K) (by omega))
  exact ⟨x, y, by simp at h; linear_combination h⟩

end BasicField

/-! ## Section 1: Symmetric 3x3 congruence and basic group/matrix counts -/

section SymmCongruence

variable {K : Type*} [Field K]

private abbrev mkGL3 (P : ConicMatrix K) (h : P.det ≠ 0) : GL (Fin 3) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero P h

private lemma quad_mul_apply (P M : ConicMatrix K) (i j : Fin 3) :
    (Pᵀ * M * P) i j =
      (P 0 i * M 0 0 + P 1 i * M 1 0 + P 2 i * M 2 0) * P 0 j +
      (P 0 i * M 0 1 + P 1 i * M 1 1 + P 2 i * M 2 1) * P 1 j +
      (P 0 i * M 0 2 + P 1 i * M 1 2 + P 2 i * M 2 2) * P 2 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]

private lemma mat_mul_apply3 (A B : ConicMatrix K) (i j : Fin 3) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]

private lemma isSymm_congruent {M P : ConicMatrix K} (hS : M.IsSymm) :
    (Pᵀ * M * P).IsSymm := by
  change (Pᵀ * M * P)ᵀ = Pᵀ * M * P
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS.eq,
    Matrix.mul_assoc]

private lemma gram_mul {X Y : ConicMatrix K} (Z : ConicMatrix K) (h : Xᵀ * X = Yᵀ * Y) :
    (X * Z)ᵀ * (X * Z) = (Y * Z)ᵀ * (Y * Z) := by
  have e (X : ConicMatrix K) : (X * Z)ᵀ * (X * Z) = Zᵀ * (Xᵀ * X) * Z := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [e, e, h]

private lemma det_congruent {M P : ConicMatrix K} :
    (Pᵀ * M * P).det = P.det * P.det * M.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

private lemma exists_congruent_nonzero_00 (hchar : 3 < ringChar K)
    (M : ConicMatrix K) (hS : M.IsSymm) (hd : M.det ≠ 0) :
    ∃ P : GL (Fin 3) K, (P.1ᵀ * M * P.1) 0 0 ≠ 0 := by
  have h2 := two_ne_zero hchar
  by_cases h00 : M 0 0 ≠ 0
  · exact ⟨1, by simpa using h00⟩
  push Not at h00
  by_cases h11 : M 1 1 ≠ 0
  · let P : ConicMatrix K := ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]
    have hdet : P.det ≠ 0 := by
      have : P.det = -1 := by rw [Matrix.det_fin_three]; simp [P]
      rw [this]; exact neg_ne_zero.2 one_ne_zero
    refine ⟨mkGL3 P hdet, ?_⟩
    change (Pᵀ * M * P) 0 0 ≠ 0
    rw [quad_mul_apply]
    simpa [P] using h11
  push Not at h11
  by_cases h22 : M 2 2 ≠ 0
  · let P : ConicMatrix K := ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]]
    have hdet : P.det ≠ 0 := by
      have : P.det = -1 := by rw [Matrix.det_fin_three]; simp [P]
      rw [this]; exact neg_ne_zero.2 one_ne_zero
    refine ⟨mkGL3 P hdet, ?_⟩
    change (Pᵀ * M * P) 0 0 ≠ 0
    rw [quad_mul_apply]
    simpa [P] using h22
  push Not at h22
  have h10 : M 1 0 = M 0 1 := hS.apply 0 1
  have h20 : M 2 0 = M 0 2 := hS.apply 0 2
  have h21 : M 2 1 = M 1 2 := hS.apply 1 2
  by_cases h01 : M 0 1 ≠ 0
  · let P : ConicMatrix K := ![![1, 0, 0], ![1, 1, 0], ![0, 0, 1]]
    have hdet : P.det ≠ 0 := by
      have : P.det = 1 := by rw [Matrix.det_fin_three]; simp [P]
      rw [this]; exact one_ne_zero
    refine ⟨mkGL3 P hdet, ?_⟩
    change (Pᵀ * M * P) 0 0 ≠ 0
    have hval : (Pᵀ * M * P) 0 0 = 2 * M 0 1 := by
      rw [quad_mul_apply]; simp [P, h00, h11, h10]; ring
    rw [hval]; exact mul_ne_zero h2 h01
  push Not at h01
  by_cases h02 : M 0 2 ≠ 0
  · let P : ConicMatrix K := ![![1, 0, 0], ![0, 1, 0], ![1, 0, 1]]
    have hdet : P.det ≠ 0 := by
      have : P.det = 1 := by rw [Matrix.det_fin_three]; simp [P]
      rw [this]; exact one_ne_zero
    refine ⟨mkGL3 P hdet, ?_⟩
    change (Pᵀ * M * P) 0 0 ≠ 0
    have hval : (Pᵀ * M * P) 0 0 = 2 * M 0 2 := by
      rw [quad_mul_apply]; simp [P, h00, h22, h20]; ring
    rw [hval]; exact mul_ne_zero h2 h02
  push Not at h02
  exfalso
  apply hd
  rw [Matrix.det_fin_three]
  simp [h00, h11, h22, h01, h02, h10, h20]

private lemma exists_congruent_diagonal (hchar : 3 < ringChar K)
    (M : ConicMatrix K) (hS : M.IsSymm) (hd : M.det ≠ 0) :
    ∃ (P : GL (Fin 3) K) (d0 d1 d2 : K),
      d0 ≠ 0 ∧ d1 ≠ 0 ∧ d2 ≠ 0 ∧ P.1ᵀ * M * P.1 = Matrix.diagonal ![d0, d1, d2] := by
  have h2 := two_ne_zero hchar
  obtain ⟨P1, h1_00⟩ := exists_congruent_nonzero_00 hchar M hS hd
  let M1 : ConicMatrix K := P1.1ᵀ * M * P1.1
  have hS1 : M1.IsSymm := isSymm_congruent hS
  have hd1 : M1.det ≠ 0 := by
    rw [det_congruent]
    exact mul_ne_zero (mul_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero P1)
      (Matrix.GeneralLinearGroup.det_ne_zero P1)) hd
  have ha : M1 0 0 ≠ 0 := h1_00
  let a := M1 0 0
  let P2m : ConicMatrix K := ![![1, -(M1 0 1 / a), -(M1 0 2 / a)], ![0, 1, 0], ![0, 0, 1]]
  have hdet2 : P2m.det ≠ 0 := by
    have : P2m.det = 1 := by rw [Matrix.det_fin_three]; simp [P2m]
    rw [this]; exact one_ne_zero
  let P2 : GL (Fin 3) K := mkGL3 P2m hdet2
  let M2 : ConicMatrix K := P2.1ᵀ * M1 * P2.1
  have hS2 : M2.IsSymm := isSymm_congruent hS1
  have hd2 : M2.det ≠ 0 := by
    rw [det_congruent]
    exact mul_ne_zero (mul_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero P2)
      (Matrix.GeneralLinearGroup.det_ne_zero P2)) hd1
  have hM2_eq : M2 = P2mᵀ * M1 * P2m := rfl
  have hM2_00 : M2 0 0 = a := by
    rw [hM2_eq, quad_mul_apply]; simp [P2m, a]
  have hM2_01 : M2 0 1 = 0 := by
    rw [hM2_eq, quad_mul_apply]; simp [P2m, a]; field_simp [ha]; ring
  have hM2_02 : M2 0 2 = 0 := by
    rw [hM2_eq, quad_mul_apply]; simp [P2m, a]; field_simp [ha]; ring
  have hM2_10 : M2 1 0 = 0 := by rw [hS2.apply 0 1, hM2_01]
  have hM2_20 : M2 2 0 = 0 := by rw [hS2.apply 0 2, hM2_02]
  have hstep3 : ∃ P3 : GL (Fin 3) K,
      (P3.1ᵀ * M2 * P3.1) 0 0 = a ∧
      (P3.1ᵀ * M2 * P3.1) 0 1 = 0 ∧ (P3.1ᵀ * M2 * P3.1) 0 2 = 0 ∧
      (P3.1ᵀ * M2 * P3.1) 1 0 = 0 ∧ (P3.1ᵀ * M2 * P3.1) 2 0 = 0 ∧
      (P3.1ᵀ * M2 * P3.1) 1 1 ≠ 0 := by
    by_cases h11 : M2 1 1 ≠ 0
    · exact ⟨1, by simpa using hM2_00, by simpa using hM2_01, by simpa using hM2_02,
        by simpa using hM2_10, by simpa using hM2_20, by simpa using h11⟩
    push Not at h11
    by_cases h22 : M2 2 2 ≠ 0
    · let Q : ConicMatrix K := ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
      have hQ : Q.det ≠ 0 := by
        have : Q.det = -1 := by rw [Matrix.det_fin_three]; simp [Q]
        rw [this]; exact neg_ne_zero.2 one_ne_zero
      refine ⟨mkGL3 Q hQ, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change (Qᵀ * M2 * Q) 0 0 = a; rw [quad_mul_apply]; simp [Q, hM2_00]
      · change (Qᵀ * M2 * Q) 0 1 = 0; rw [quad_mul_apply]; simp [Q, hM2_02]
      · change (Qᵀ * M2 * Q) 0 2 = 0; rw [quad_mul_apply]; simp [Q, hM2_01]
      · change (Qᵀ * M2 * Q) 1 0 = 0; rw [quad_mul_apply]; simp [Q, hM2_20]
      · change (Qᵀ * M2 * Q) 2 0 = 0; rw [quad_mul_apply]; simp [Q, hM2_10]
      · change (Qᵀ * M2 * Q) 1 1 ≠ 0; rw [quad_mul_apply]; simpa [Q] using h22
    push Not at h22
    have h2_21 : M2 2 1 = M2 1 2 := hS2.apply 1 2
    have h12 : M2 1 2 ≠ 0 := by
      intro h0
      apply hd2
      rw [Matrix.det_fin_three]
      simp [hM2_01, hM2_02, hM2_10, hM2_20, h11, h22, h0, h2_21]
    let Q : ConicMatrix K := ![![1, 0, 0], ![0, 1, 0], ![0, 1, 1]]
    have hQ : Q.det ≠ 0 := by
      have : Q.det = 1 := by rw [Matrix.det_fin_three]; simp [Q]
      rw [this]; exact one_ne_zero
    refine ⟨mkGL3 Q hQ, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (Qᵀ * M2 * Q) 0 0 = a; rw [quad_mul_apply]; simp [Q, hM2_00]
    · change (Qᵀ * M2 * Q) 0 1 = 0; rw [quad_mul_apply]; simp [Q, hM2_01, hM2_02]
    · change (Qᵀ * M2 * Q) 0 2 = 0; rw [quad_mul_apply]; simp [Q, hM2_02]
    · change (Qᵀ * M2 * Q) 1 0 = 0; rw [quad_mul_apply]; simp [Q, hM2_10, hM2_20]
    · change (Qᵀ * M2 * Q) 2 0 = 0; rw [quad_mul_apply]; simp [Q, hM2_20]
    · change (Qᵀ * M2 * Q) 1 1 ≠ 0
      have hval : (Qᵀ * M2 * Q) 1 1 = 2 * M2 1 2 := by
        rw [quad_mul_apply]; simp [Q, h11, h22, h2_21]; ring
      rw [hval]; exact mul_ne_zero h2 h12
  obtain ⟨P3, h3_00, h3_01, h3_02, h3_10, h3_20, h3_11⟩ := hstep3
  let M3 : ConicMatrix K := P3.1ᵀ * M2 * P3.1
  have hM3_00 : M3 0 0 = a := h3_00
  have hM3_01 : M3 0 1 = 0 := h3_01
  have hM3_02 : M3 0 2 = 0 := h3_02
  have hM3_10 : M3 1 0 = 0 := h3_10
  have hM3_20 : M3 2 0 = 0 := h3_20
  have hS3 : M3.IsSymm := isSymm_congruent hS2
  have hd3 : M3.det ≠ 0 := by
    rw [det_congruent]
    exact mul_ne_zero (mul_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero P3)
      (Matrix.GeneralLinearGroup.det_ne_zero P3)) hd2
  have hb : M3 1 1 ≠ 0 := h3_11
  let b := M3 1 1
  have h3_21 : M3 2 1 = M3 1 2 := hS3.apply 1 2
  let P4m : ConicMatrix K := ![![1, 0, 0], ![0, 1, -(M3 1 2 / b)], ![0, 0, 1]]
  have hdet4 : P4m.det ≠ 0 := by
    have : P4m.det = 1 := by rw [Matrix.det_fin_three]; simp [P4m]
    rw [this]; exact one_ne_zero
  let P4 : GL (Fin 3) K := mkGL3 P4m hdet4
  let M4 : ConicMatrix K := P4.1ᵀ * M3 * P4.1
  have hd4 : M4.det ≠ 0 := by
    rw [det_congruent]
    exact mul_ne_zero (mul_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero P4)
      (Matrix.GeneralLinearGroup.det_ne_zero P4)) hd3
  have hM4_eq : M4 = P4mᵀ * M3 * P4m := rfl
  have hdiag : M4 = Matrix.diagonal ![a, b, M4 2 2] := by
    ext i j
    match i, j with
    | 0, 0 => rw [hM4_eq, quad_mul_apply]; simp [P4m, hM3_00]
    | 0, 1 => rw [hM4_eq, quad_mul_apply]; simp [P4m, hM3_01]
    | 0, 2 => rw [hM4_eq, quad_mul_apply]; simp [P4m, hM3_01, hM3_02]
    | 1, 0 => rw [hM4_eq, quad_mul_apply]; simp [P4m, hM3_10]
    | 1, 1 => rw [hM4_eq, quad_mul_apply]; simp [P4m, b]
    | 1, 2 => rw [hM4_eq, quad_mul_apply]; simp [P4m, b]; field_simp [hb]; ring
    | 2, 0 => rw [hM4_eq, quad_mul_apply]; simp [P4m, hM3_10, hM3_20]
    | 2, 1 => rw [hM4_eq, quad_mul_apply]; simp [P4m, h3_21, b]; field_simp [hb]; ring
    | 2, 2 => simp
  have hc : M4 2 2 ≠ 0 := by
    intro h0
    apply hd4
    rw [hdiag, Matrix.det_diagonal]
    simp [Fin.prod_univ_three, h0]
  refine ⟨P1 * P2 * P3 * P4, a, b, M4 2 2, ha, hb, hc, ?_⟩
  have hmul : (P1 * P2 * P3 * P4).1ᵀ * M * (P1 * P2 * P3 * P4).1 = M4 := by
    simp [M4, M3, M2, M1, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hmul]
  exact hdiag

variable [Fintype K]

private lemma diag_congruent_11d (hchar : 3 < ringChar K) {a b c : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ∃ P : GL (Fin 3) K,
      P.1ᵀ * Matrix.diagonal ![a, b, c] * P.1 = Matrix.diagonal ![1, 1, a * b * c] := by
  obtain ⟨x, y, hxy⟩ := exists_sum_sq hchar ha hb 1
  let Q1m : ConicMatrix K := ![![x, -(b * y), 0], ![y, a * x, 0], ![0, 0, 1]]
  have hQ1det : Q1m.det ≠ 0 := by
    have : Q1m.det = a * x ^ 2 + b * y ^ 2 := by rw [Matrix.det_fin_three]; simp [Q1m]; ring
    rw [this, hxy]; exact one_ne_zero
  let Q1 : GL (Fin 3) K := mkGL3 Q1m hQ1det
  have hQ1 : Q1.1ᵀ * Matrix.diagonal ![a, b, c] * Q1.1 = Matrix.diagonal ![1, a * b, c] := by
    change Q1mᵀ * Matrix.diagonal ![a, b, c] * Q1m = Matrix.diagonal ![1, a * b, c]
    ext i j
    match i, j with
    | 0, 0 => rw [quad_mul_apply]; simp [Q1m]; linear_combination hxy
    | 0, 1 => rw [quad_mul_apply]; simp [Q1m]; ring
    | 0, 2 => rw [quad_mul_apply]; simp [Q1m]
    | 1, 0 => rw [quad_mul_apply]; simp [Q1m]; ring
    | 1, 1 => rw [quad_mul_apply]; simp [Q1m]; linear_combination a * b * hxy
    | 1, 2 => rw [quad_mul_apply]; simp [Q1m]
    | 2, 0 => rw [quad_mul_apply]; simp [Q1m]
    | 2, 1 => rw [quad_mul_apply]; simp [Q1m]
    | 2, 2 => rw [quad_mul_apply]; simp [Q1m]
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  obtain ⟨u, v, huv⟩ := exists_sum_sq hchar hab hc 1
  let Q2m : ConicMatrix K := ![![1, 0, 0], ![0, u, -(c * v)], ![0, v, (a * b) * u]]
  have hQ2det : Q2m.det ≠ 0 := by
    have : Q2m.det = a * b * u ^ 2 + c * v ^ 2 := by rw [Matrix.det_fin_three]; simp [Q2m]; ring
    rw [this, huv]; exact one_ne_zero
  let Q2 : GL (Fin 3) K := mkGL3 Q2m hQ2det
  have hQ2 : Q2.1ᵀ * Matrix.diagonal ![1, a * b, c] * Q2.1 = Matrix.diagonal ![1, 1, a * b * c] := by
    change Q2mᵀ * Matrix.diagonal ![1, a * b, c] * Q2m = Matrix.diagonal ![1, 1, a * b * c]
    ext i j
    match i, j with
    | 0, 0 => rw [quad_mul_apply]; simp [Q2m]
    | 0, 1 => rw [quad_mul_apply]; simp [Q2m]
    | 0, 2 => rw [quad_mul_apply]; simp [Q2m]
    | 1, 0 => rw [quad_mul_apply]; simp [Q2m]
    | 1, 1 => rw [quad_mul_apply]; simp [Q2m]; linear_combination huv
    | 1, 2 => rw [quad_mul_apply]; simp [Q2m]; ring
    | 2, 0 => rw [quad_mul_apply]; simp [Q2m]
    | 2, 1 => rw [quad_mul_apply]; simp [Q2m]; ring
    | 2, 2 => rw [quad_mul_apply]; simp [Q2m]; linear_combination (a * b) * c * huv
  refine ⟨Q1 * Q2, ?_⟩
  have : (Q1 * Q2).1ᵀ * Matrix.diagonal ![a, b, c] * (Q1 * Q2).1 =
      Q2.1ᵀ * (Q1.1ᵀ * Matrix.diagonal ![a, b, c] * Q1.1) * Q2.1 := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [this, hQ1, hQ2]

lemma symm_congruent_one_iff_isSquare_det (hchar : 3 < ringChar K)
    (M : ConicMatrix K) (hS : M.IsSymm) (hd : M.det ≠ 0) :
    (∃ P : GL (Fin 3) K, P.1ᵀ * P.1 = M) ↔ IsSquare M.det := by
  constructor
  · rintro ⟨P, rfl⟩
    refine ⟨P.1.det, ?_⟩
    rw [Matrix.det_mul, Matrix.det_transpose]
  · rintro ⟨s, hs⟩
    obtain ⟨P1, d0, d1, d2, hd0, hd1, hd2, hP1⟩ := exists_congruent_diagonal hchar M hS hd
    obtain ⟨P2, hP2⟩ := diag_congruent_11d hchar hd0 hd1 hd2
    let Q : GL (Fin 3) K := P1 * P2
    have hQ : Q.1ᵀ * M * Q.1 = Matrix.diagonal ![1, 1, d0 * d1 * d2] := by
      have : Q.1ᵀ * M * Q.1 = P2.1ᵀ * (P1.1ᵀ * M * P1.1) * P2.1 := by
        simp [Q, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [this, hP1, hP2]
    have hdetQ : d0 * d1 * d2 = (Q.1.det * s) * (Q.1.det * s) := by
      have h1 := congrArg Matrix.det hQ
      rw [det_congruent, Matrix.det_diagonal] at h1
      simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_mul] at h1
      linear_combination -h1 + Q.1.det * Q.1.det * hs
    let t := Q.1.det * s
    have ht : t ≠ 0 := by
      intro h0
      have : d0 * d1 * d2 = 0 := by rw [hdetQ]; change t * t = 0; rw [h0, mul_zero]
      exact mul_ne_zero (mul_ne_zero hd0 hd1) hd2 this
    let Dm : ConicMatrix K := Matrix.diagonal ![1, 1, t⁻¹]
    have hDdet : Dm.det ≠ 0 := by
      rw [Matrix.det_diagonal]
      simp [Fin.prod_univ_three, ht]
    let D : GL (Fin 3) K := mkGL3 Dm hDdet
    have hQD : (Q * D).1ᵀ * M * (Q * D).1 = 1 := by
      have : (Q * D).1ᵀ * M * (Q * D).1 = Dmᵀ * (Q.1ᵀ * M * Q.1) * Dm := by
        change (Q.1 * Dm)ᵀ * M * (Q.1 * Dm) = Dmᵀ * (Q.1ᵀ * M * Q.1) * Dm
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [this, hQ]
      ext i j
      match i, j with
      | 0, 0 => rw [quad_mul_apply]; simp [Dm]
      | 0, 1 => rw [quad_mul_apply]; simp [Dm]
      | 0, 2 => rw [quad_mul_apply]; simp [Dm]
      | 1, 0 => rw [quad_mul_apply]; simp [Dm]
      | 1, 1 => rw [quad_mul_apply]; simp [Dm]
      | 1, 2 => rw [quad_mul_apply]; simp [Dm]
      | 2, 0 => rw [quad_mul_apply]; simp [Dm]
      | 2, 1 => rw [quad_mul_apply]; simp [Dm]
      | 2, 2 =>
        rw [quad_mul_apply]; simp [Dm]
        rw [hdetQ]
        change t⁻¹ * (t * t) * t⁻¹ = 1
        field_simp [ht]
    let R : GL (Fin 3) K := Q * D
    have hR : R.1ᵀ * M * R.1 = 1 := hQD
    have hRinv_mul : R.1 * (R⁻¹ : GL (Fin 3) K).1 = 1 := Units.mul_inv R
    have hRinv_mulT : (R⁻¹ : GL (Fin 3) K).1ᵀ * R.1ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hRinv_mul, Matrix.transpose_one]
    refine ⟨R⁻¹, ?_⟩
    calc (R⁻¹ : GL (Fin 3) K).1ᵀ * (R⁻¹ : GL (Fin 3) K).1
        = (R⁻¹ : GL (Fin 3) K).1ᵀ * 1 * (R⁻¹ : GL (Fin 3) K).1 := by simp
      _ = (R⁻¹ : GL (Fin 3) K).1ᵀ * (R.1ᵀ * M * R.1) * (R⁻¹ : GL (Fin 3) K).1 := by rw [hR]
      _ = ((R⁻¹ : GL (Fin 3) K).1ᵀ * R.1ᵀ) * M * (R.1 * (R⁻¹ : GL (Fin 3) K).1) := by
            simp [Matrix.mul_assoc]
      _ = M := by rw [hRinv_mulT, hRinv_mul]; simp

lemma symm_exists_scale_congruent_one (hchar : 3 < ringChar K)
    (A : ConicMatrix K) (hS : A.IsSymm) (hd : A.det ≠ 0) :
    ∃ (c : Kˣ) (P : GL (Fin 3) K), A = (c : K) • (P.1ᵀ * P.1) := by
  let c : Kˣ := Units.mk0 A.det hd
  let M : ConicMatrix K := ((c⁻¹ : Kˣ) : K) • A
  have hMS : M.IsSymm := by
    change (((c⁻¹ : Kˣ) : K) • A)ᵀ = ((c⁻¹ : Kˣ) : K) • A
    rw [Matrix.transpose_smul, hS.eq]
  have hMdet : M.det = (A.det⁻¹) * (A.det⁻¹) := by
    simp [M, c, Fintype.card_fin]
    field_simp [hd]
  have hMd0 : M.det ≠ 0 := by
    rw [hMdet]; exact mul_ne_zero (inv_ne_zero hd) (inv_ne_zero hd)
  have hMsq : IsSquare M.det := ⟨A.det⁻¹, hMdet⟩
  obtain ⟨P, hP⟩ := (symm_congruent_one_iff_isSquare_det hchar M hMS hMd0).2 hMsq
  refine ⟨c, P, ?_⟩
  rw [hP]
  simp [M, smul_smul, c, mul_inv_cancel₀ hd]

/-! ### Counting invertible symmetric 3x3 matrices, GL_3(K), and O_3(K) -/

private def symmOf (a b c d e f : K) : ConicMatrix K :=
  ![![a, b, c], ![b, d, e], ![c, e, f]]

private lemma card_quad2_ne_zero [DecidableEq K] :
    (Finset.univ.filter fun p : K × K × K => p.1 * p.2.2 - p.2.1 ^ 2 ≠ 0).card =
      Fintype.card K ^ 2 * (Fintype.card K - 1) := by
  set q := Fintype.card K
  have hq : 1 ≤ q := Fintype.card_pos
  let S := Finset.univ.filter fun p : K × K × K => p.1 * p.2.2 - p.2.1 ^ 2 ≠ 0
  let S1 := S.filter fun p => p.1 ≠ 0
  let S2 := S.filter fun p => p.1 = 0
  have hpart : S.card = S1.card + S2.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext p; simp only [S1, S2, Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]; intro p h1 h2; simp only [S1, S2, Finset.mem_filter] at h1 h2
      exact h1.2 h2.2
  have hS1 : S1.card = (q - 1) * q * (q - 1) := by
    have hbij : S1.card =
        ((Finset.univ.erase (0 : K)) ×ˢ (Finset.univ : Finset K) ×ˢ (Finset.univ.erase (0 : K))).card := by
      refine Finset.card_bij (fun p _ => (p.1, p.2.1, p.2.2 - p.2.1 ^ 2 / p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        refine ⟨hp.2, ?_⟩
        intro h0
        apply hp.1
        have h1 : p.2.2 = p.2.1 ^ 2 / p.1 := sub_eq_zero.1 h0
        rw [h1]; field_simp [hp.2]; ring
      · intro p1 hp1 p2 hp2 heq
        simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        simp only [Prod.mk.injEq] at heq
        rcases p1 with ⟨u1, v1, w1⟩; rcases p2 with ⟨u2, v2, w2⟩
        simp only at heq
        rcases heq with ⟨rfl, rfl, h3⟩
        have hw : w1 = w2 := by linear_combination h3
        subst hw; rfl
      · intro r hr
        simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true, true_and] at hr
        rcases r with ⟨u, v, z⟩
        simp only at hr
        refine ⟨(u, v, z + v ^ 2 / u), ?_, ?_⟩
        · simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, hr.1⟩
          have : u * (z + v ^ 2 / u) - v ^ 2 = u * z := by field_simp [hr.1]; ring
          rw [this]; exact mul_ne_zero hr.1 hr.2
        · simp
    rw [hbij, Finset.card_product, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
    ring
  have hS2 : S2.card = (q - 1) * q := by
    have hbij : S2.card = ((Finset.univ.erase (0 : K)) ×ˢ (Finset.univ : Finset K)).card := by
      refine Finset.card_bij (fun p _ => (p.2.1, p.2.2)) ?_ ?_ ?_
      · intro p hp
        simp only [S2, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true]
        intro hv
        apply hp.1
        simp [hp.2, hv]
      · intro p1 hp1 p2 hp2 heq
        simp only [S2, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        simp only [Prod.mk.injEq] at heq
        rcases p1 with ⟨u1, v1, w1⟩; rcases p2 with ⟨u2, v2, w2⟩
        simp only at hp1 hp2 heq
        rw [hp1.2, hp2.2, heq.1, heq.2]
      · intro r hr
        simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true] at hr
        refine ⟨(0, r.1, r.2), ?_, rfl⟩
        simp only [S2, S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by simp [hr], trivial⟩
    rw [hbij, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  rw [hpart, hS1, hS2]
  zify [hq]; ring

lemma card_symm_inv [DecidableEq K] (hchar : 3 < ringChar K) :
    (Finset.univ.filter fun A : ConicMatrix K => A.IsSymm ∧ A.det ≠ 0).card =
      (Fintype.card K - 1) * (Fintype.card K ^ 5 - Fintype.card K ^ 2) := by
  set q := Fintype.card K
  have hq : 5 ≤ q := card_ge_five hchar
  let T := Finset.univ.filter fun p : (K × K × K) × (K × K × K) =>
    (symmOf p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2).det ≠ 0
  have hsymm_bij : (Finset.univ.filter fun A : ConicMatrix K => A.IsSymm ∧ A.det ≠ 0).card = T.card := by
    refine Finset.card_bij (fun A _ => ((A 0 0, A 0 1, A 0 2), (A 1 1, A 1 2, A 2 2))) ?_ ?_ ?_
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      have hEq : symmOf (A 0 0) (A 0 1) (A 0 2) (A 1 1) (A 1 2) (A 2 2) = A := by
        have h10 : A 1 0 = A 0 1 := hA.1.apply 0 1
        have h20 : A 2 0 = A 0 2 := hA.1.apply 0 2
        have h21 : A 2 1 = A 1 2 := hA.1.apply 1 2
        ext i j; match i, j with
        | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
          simp [symmOf, h10, h20, h21]
      rw [hEq]; exact hA.2
    · intro A1 hA1 A2 hA2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA1 hA2
      simp only [Prod.mk.injEq] at heq
      have h1_10 : A1 1 0 = A1 0 1 := hA1.1.apply 0 1
      have h1_20 : A1 2 0 = A1 0 2 := hA1.1.apply 0 2
      have h1_21 : A1 2 1 = A1 1 2 := hA1.1.apply 1 2
      have h2_10 : A2 1 0 = A2 0 1 := hA2.1.apply 0 1
      have h2_20 : A2 2 0 = A2 0 2 := hA2.1.apply 0 2
      have h2_21 : A2 2 1 = A2 1 2 := hA2.1.apply 1 2
      ext i j; match i, j with
      | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
        simp [h1_10, h1_20, h1_21, h2_10, h2_20, h2_21,
          heq.1.1, heq.1.2.1, heq.1.2.2, heq.2.1, heq.2.2.1, heq.2.2.2]
    · intro p hp
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨symmOf p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, hp⟩
        change (symmOf p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2)ᵀ =
          symmOf p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2
        ext i j
        rw [Matrix.transpose_apply]
        match i, j with
        | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
          simp [symmOf]
      · simp [symmOf]
  rw [hsymm_bij]
  let T1 := T.filter fun p => p.1.1 ≠ 0
  let T2 := T.filter fun p => p.1.1 = 0 ∧ p.1.2.1 ≠ 0
  let T3 := T.filter fun p => p.1.1 = 0 ∧ p.1.2.1 = 0 ∧ p.1.2.2 ≠ 0
  have hT_union : T = T1 ∪ T2 ∪ T3 := by
    ext p
    simp only [T1, T2, T3, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      by_cases ha : p.1.1 ≠ 0
      · exact Or.inl (Or.inl ⟨hp, ha⟩)
      push Not at ha
      by_cases hb : p.1.2.1 ≠ 0
      · exact Or.inl (Or.inr ⟨hp, ha, hb⟩)
      push Not at hb
      by_cases hc : p.1.2.2 ≠ 0
      · exact Or.inr ⟨hp, ha, hb, hc⟩
      push Not at hc
      exfalso
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      apply hp
      rw [Matrix.det_fin_three]; simp [symmOf, ha, hb, hc]
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hd12 : Disjoint T1 T2 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [T1, T2, Finset.mem_filter] at h1 h2; exact h1.2 h2.2.1
  have hd123 : Disjoint (T1 ∪ T2) T3 := by
    rw [Finset.disjoint_left]; intro p h12 h3
    simp only [T1, T2, T3, Finset.mem_union, Finset.mem_filter] at h12 h3
    rcases h12 with h1 | h2
    · exact h1.2 h3.2.1
    · exact h2.2.2 h3.2.2.1
  have hT_card : T.card = T1.card + T2.card + T3.card := by
    rw [hT_union, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
  let Q2 := Finset.univ.filter fun r : K × K × K => r.1 * r.2.2 - r.2.1 ^ 2 ≠ 0
  have hT1 : T1.card = (q - 1) * q * q * (q ^ 2 * (q - 1)) := by
    have hbij : T1.card =
        (((Finset.univ.erase (0 : K)) ×ˢ (Finset.univ : Finset K) ×ˢ (Finset.univ : Finset K)) ×ˢ Q2).card := by
      refine Finset.card_bij
        (fun p _ => ((p.1.1, p.1.2.1, p.1.2.2),
          (p.2.1 - p.1.2.1 ^ 2 / p.1.1, p.2.2.1 - p.1.2.1 * p.1.2.2 / p.1.1,
           p.2.2.2 - p.1.2.2 ^ 2 / p.1.1))) ?_ ?_ ?_
      · intro p hp
        simp only [T1, T, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Q2, Finset.mem_product, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
          and_true, true_and]
        refine ⟨hp.2, ?_⟩
        intro h0
        apply hp.1
        have hdet : (symmOf p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2).det =
            p.1.1 * ((p.2.1 - p.1.2.1 ^ 2 / p.1.1) * (p.2.2.2 - p.1.2.2 ^ 2 / p.1.1) -
              (p.2.2.1 - p.1.2.1 * p.1.2.2 / p.1.1) ^ 2) := by
          rw [Matrix.det_fin_three]; simp [symmOf]; field_simp [hp.2]; ring
        rw [hdet, h0, mul_zero]
      · intro p1 hp1 p2 hp2 heq
        simp only [Prod.mk.injEq] at heq
        rcases p1 with ⟨⟨a1, b1, c1⟩, ⟨d1, e1, f1⟩⟩
        rcases p2 with ⟨⟨a2, b2, c2⟩, ⟨d2, e2, f2⟩⟩
        simp only at heq
        rcases heq with ⟨⟨rfl, rfl, rfl⟩, ⟨hd, he, hf⟩⟩
        have hd' : d1 = d2 := by linear_combination hd
        have he' : e1 = e2 := by linear_combination he
        have hf' : f1 = f2 := by linear_combination hf
        subst hd'; subst he'; subst hf'; rfl
      · intro r hr
        simp only [Q2, Finset.mem_product, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
          and_true, true_and] at hr
        rcases r with ⟨⟨a, b, c⟩, ⟨d', e', f'⟩⟩
        simp only at hr
        refine ⟨((a, b, c), (d' + b ^ 2 / a, e' + b * c / a, f' + c ^ 2 / a)), ?_, ?_⟩
        · simp only [T1, T, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, hr.1⟩
          have hdet : (symmOf a b c (d' + b ^ 2 / a) (e' + b * c / a) (f' + c ^ 2 / a)).det =
              a * (d' * f' - e' ^ 2) := by
            rw [Matrix.det_fin_three]; simp [symmOf]; field_simp [hr.1]; ring
          rw [hdet]; exact mul_ne_zero hr.1 hr.2
        · simp
    rw [hbij, Finset.card_product, Finset.card_product, Finset.card_product,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_quad2_ne_zero]
    ring
  have hT2 : T2.card = (q - 1) * q * q * q * (q - 1) := by
    have hbij : T2.card =
        ((Finset.univ.erase (0 : K)) ×ˢ (Finset.univ : Finset K) ×ˢ (Finset.univ : Finset K) ×ˢ
         (Finset.univ : Finset K) ×ˢ (Finset.univ.erase (0 : K))).card := by
      refine Finset.card_bij
        (fun p _ => (p.1.2.1, p.1.2.2, p.2.1, p.2.2.1,
          p.2.2.2 - (2 * p.1.2.1 * p.1.2.2 * p.2.2.1 - p.1.2.2 ^ 2 * p.2.1) / p.1.2.1 ^ 2))
        ?_ ?_ ?_
      · intro p hp
        simp only [T2, T, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        refine ⟨hp.2.2, ?_⟩
        intro h0
        apply hp.1
        have hdet : (symmOf p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2).det =
            -(p.1.2.1 ^ 2) * (p.2.2.2 -
              (2 * p.1.2.1 * p.1.2.2 * p.2.2.1 - p.1.2.2 ^ 2 * p.2.1) / p.1.2.1 ^ 2) := by
          rw [Matrix.det_fin_three]; simp [symmOf, hp.2.1]; field_simp [hp.2.2]; ring
        rw [hdet, h0, mul_zero]
      · intro p1 hp1 p2 hp2 heq
        simp only [T2, T, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        simp only [Prod.mk.injEq] at heq
        rcases p1 with ⟨⟨a1, b1, c1⟩, ⟨d1, e1, f1⟩⟩
        rcases p2 with ⟨⟨a2, b2, c2⟩, ⟨d2, e2, f2⟩⟩
        simp only at hp1 hp2 heq
        rcases heq with ⟨rfl, rfl, rfl, rfl, hf⟩
        have ha1 : a1 = 0 := hp1.2.1
        have ha2 : a2 = 0 := hp2.2.1
        have hf' : f1 = f2 := by linear_combination hf
        subst ha1; subst ha2; subst hf'; rfl
      · intro r hr
        simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true, true_and] at hr
        rcases r with ⟨b, c, d, e, z⟩
        simp only at hr
        refine ⟨((0, b, c), (d, e, z + (2 * b * c * e - c ^ 2 * d) / b ^ 2)), ?_, ?_⟩
        · simp only [T2, T, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, hr.1⟩
          have hdet : (symmOf 0 b c d e (z + (2 * b * c * e - c ^ 2 * d) / b ^ 2)).det =
              -(b ^ 2) * z := by
            rw [Matrix.det_fin_three]; simp [symmOf]; field_simp [hr.1]; ring
          rw [hdet]
          exact mul_ne_zero (neg_ne_zero.2 (pow_ne_zero 2 hr.1)) hr.2
        · simp
    rw [hbij, Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_product,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    ring
  have hT3 : T3.card = (q - 1) * q * q * (q - 1) := by
    have hbij : T3.card =
        ((Finset.univ.erase (0 : K)) ×ˢ (Finset.univ : Finset K) ×ˢ (Finset.univ : Finset K) ×ˢ
         (Finset.univ.erase (0 : K))).card := by
      refine Finset.card_bij (fun p _ => (p.1.2.2, p.2.2.1, p.2.2.2, p.2.1)) ?_ ?_ ?_
      · intro p hp
        simp only [T3, T, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        refine ⟨hp.2.2.2, ?_⟩
        intro hd0
        apply hp.1
        rw [Matrix.det_fin_three]; simp [symmOf, hp.2.1, hp.2.2.1, hd0]
      · intro p1 hp1 p2 hp2 heq
        simp only [T3, T, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        simp only [Prod.mk.injEq] at heq
        rcases p1 with ⟨⟨a1, b1, c1⟩, ⟨d1, e1, f1⟩⟩
        rcases p2 with ⟨⟨a2, b2, c2⟩, ⟨d2, e2, f2⟩⟩
        simp only at hp1 hp2 heq
        rw [hp1.2.1, hp2.2.1, hp1.2.2.1, hp2.2.2.1, heq.1, heq.2.1, heq.2.2.1, heq.2.2.2]
      · intro r hr
        simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true, true_and] at hr
        rcases r with ⟨c, e, f, d⟩
        simp only at hr
        refine ⟨((0, 0, c), (d, e, f)), ?_, rfl⟩
        simp only [T3, T, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, hr.1⟩
        have hdet : (symmOf 0 0 c d e f).det = -(c ^ 2 * d) := by
          rw [Matrix.det_fin_three]; simp [symmOf]; ring
        rw [hdet]
        exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 hr.1) hr.2)
    rw [hbij, Finset.card_product, Finset.card_product, Finset.card_product,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    ring
  rw [hT_card, hT1, hT2, hT3]
  have hq1 : 1 ≤ q := by omega
  have hq25 : q ^ 2 ≤ q ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  zify [hq1, hq25]
  ring

lemma card_GL3 [DecidableEq K] :
    Fintype.card (GL (Fin 3) K) =
      (Fintype.card K ^ 3 - 1) * (Fintype.card K ^ 3 - Fintype.card K) *
      (Fintype.card K ^ 3 - Fintype.card K ^ 2) := by
  rw [← Nat.card_eq_fintype_card, Matrix.card_GL_field]
  simp [Fin.prod_univ_three]

lemma card_O3 [DecidableEq K] (hchar : 3 < ringChar K) :
    (Finset.univ.filter fun P : GL (Fin 3) K => P.1ᵀ * P.1 = 1).card =
      2 * Fintype.card K * (Fintype.card K ^ 2 - 1) := by
  set q := Fintype.card K
  have hq : 5 ≤ q := card_ge_five hchar
  let O3 := Finset.univ.filter fun P : GL (Fin 3) K => P.1ᵀ * P.1 = 1
  let Sinv := Finset.univ.filter fun M : ConicMatrix K => M.IsSymm ∧ M.det ≠ 0
  let Ssq := Sinv.filter fun M => IsSquare M.det
  obtain ⟨η, hη0, hη, hηinv⟩ := exists_nonsquare hchar
  have h2Ssq : 2 * Ssq.card = Sinv.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := Sinv) (fun M : ConicMatrix K => IsSquare M.det),
      two_mul]
    congr 1
    refine Finset.card_nbij' (fun M : ConicMatrix K => η • M) (η⁻¹ • ·) ?_ ?_ ?_ ?_ <;> intro M hM <;>
      simp only [Ssq, Sinv, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hM ⊢
    · rw [Matrix.det_smul, Fintype.card_fin, isSquare_cube_mul_nonsquare hη0 hη hM.1.2]
      exact ⟨⟨hM.1.1.smul η, mul_ne_zero (pow_ne_zero 3 hη0) hM.1.2⟩, not_not.2 hM.2⟩
    · rw [Matrix.det_smul, Fintype.card_fin, isSquare_cube_mul_nonsquare (inv_ne_zero hη0) hηinv hM.1.2]
      exact ⟨⟨hM.1.1.smul _, mul_ne_zero (pow_ne_zero 3 (inv_ne_zero hη0)) hM.1.2⟩, hM.2⟩
    all_goals simp [smul_smul, hη0]
  have hfib : ∀ M ∈ Ssq, (Finset.univ.filter fun P : GL (Fin 3) K => P.1ᵀ * P.1 = M).card = O3.card := by
    intro M hM
    simp only [Ssq, Sinv, Finset.mem_filter, Finset.mem_univ, true_and] at hM
    obtain ⟨P0, rfl⟩ := (symm_congruent_one_iff_isSquare_det hchar M hM.1.1 hM.1.2).2 hM.2
    refine Finset.card_nbij' (· * P0⁻¹) (· * P0) ?_ ?_ (fun _ _ => by simp) (fun _ _ => by simp) <;>
      intro P hP <;> simp only [O3, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hP ⊢
    · simpa using gram_mul (P0⁻¹).1 hP
    · simpa using gram_mul P0.1 (hP.trans (by simp : (1 : ConicMatrix K) = 1ᵀ * 1))
  have hmul : 2 * Fintype.card (GL (Fin 3) K) = Sinv.card * O3.card := by
    rw [← h2Ssq, mul_assoc, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (f := fun P : GL (Fin 3) K => P.1ᵀ * P.1) (t := Ssq) fun P _ => ?_,
      Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
    simp [Ssq, Sinv, Matrix.isSymm_transpose_mul_self, Matrix.GeneralLinearGroup.det_ne_zero]
  rw [card_GL3, card_symm_inv hchar] at hmul
  change 2 * ((q ^ 3 - 1) * (q ^ 3 - q) * (q ^ 3 - q ^ 2)) = (q - 1) * (q ^ 5 - q ^ 2) * O3.card at hmul
  have hp {a b : ℕ} (h : a ≤ b) : q ^ a ≤ q ^ b := Nat.pow_le_pow_right (by omega) h
  refine Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega) (Nat.sub_pos_of_lt
    (Nat.pow_lt_pow_right (by omega) (by omega : 2 < 5)))) (hmul.symm.trans ?_)
  zify [(by simpa using hp (by omega : 0 ≤ 2) : 1 ≤ q ^ 2), (by simpa using hp (by omega : 0 ≤ 3) : 1 ≤ q ^ 3),
    hp (by omega : 2 ≤ 5), (by simpa using hp (by omega : 1 ≤ 3) : q ≤ q ^ 3), hp (by omega : 2 ≤ 3),
    (by omega : 1 ≤ q)]
  ring

end SymmCongruence

/-! ## Section 2: Normalization and Congruence Invariance -/

section NormalizationAndInvariance

variable {K : Type*} [Field K]

private def firstNonzeroVal [DecidableEq K] (A : ConicMatrix K) : K :=
  if A 0 0 ≠ 0 then A 0 0
  else if A 0 1 ≠ 0 then A 0 1
  else if A 0 2 ≠ 0 then A 0 2
  else if A 1 0 ≠ 0 then A 1 0
  else if A 1 1 ≠ 0 then A 1 1
  else if A 1 2 ≠ 0 then A 1 2
  else if A 2 0 ≠ 0 then A 2 0
  else if A 2 1 ≠ 0 then A 2 1
  else A 2 2

private lemma firstNonzeroVal_ne_zero [DecidableEq K] {A : ConicMatrix K} (hA : A ≠ 0) :
    firstNonzeroVal A ≠ 0 := by
  unfold firstNonzeroVal
  by_cases h00 : A 0 0 ≠ 0; · simp [h00]
  push Not at h00
  by_cases h01 : A 0 1 ≠ 0; · simp [h00, h01]
  push Not at h01
  by_cases h02 : A 0 2 ≠ 0; · simp [h00, h01, h02]
  push Not at h02
  by_cases h10 : A 1 0 ≠ 0; · simp [h00, h01, h02, h10]
  push Not at h10
  by_cases h11 : A 1 1 ≠ 0; · simp [h00, h01, h02, h10, h11]
  push Not at h11
  by_cases h12 : A 1 2 ≠ 0; · simp [h00, h01, h02, h10, h11, h12]
  push Not at h12
  by_cases h20 : A 2 0 ≠ 0; · simp [h00, h01, h02, h10, h11, h12, h20]
  push Not at h20
  by_cases h21 : A 2 1 ≠ 0; · simp [h00, h01, h02, h10, h11, h12, h20, h21]
  push Not at h21
  simp only [h00, h01, h02, h10, h11, h12, h20, h21, ne_eq, not_true_eq_false, ↓reduceIte]
  intro h22
  apply hA
  ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h02, h10, h11, h12, h20, h21, h22]

private lemma isNormalized_inv_smul_firstNonzeroVal [DecidableEq K] {A : ConicMatrix K}
    (hA : A ≠ 0) : IsNormalized ((firstNonzeroVal A)⁻¹ • A) := by
  have hfnz := firstNonzeroVal_ne_zero hA
  unfold firstNonzeroVal at hfnz ⊢
  by_cases h00 : A 0 0 ≠ 0
  · refine ⟨0, 0, by simp [h00], ?_⟩
    intro k l h; fin_cases k <;> fin_cases l <;> simp at h
  push Not at h00
  by_cases h01 : A 0 1 ≠ 0
  · refine ⟨0, 1, by simp [h00, h01], ?_⟩
    intro k l h; fin_cases k <;> fin_cases l <;> simp [h00] at h ⊢
  push Not at h01
  by_cases h02 : A 0 2 ≠ 0
  · refine ⟨0, 2, by simp [h00, h01, h02], ?_⟩
    intro k l h; fin_cases k <;> fin_cases l <;> simp [h00, h01] at h ⊢
  push Not at h02
  by_cases h10 : A 1 0 ≠ 0
  · refine ⟨1, 0, by simp [h00, h01, h02, h10], ?_⟩
    intro k l h; fin_cases k <;> fin_cases l <;> simp [h00, h01, h02] at h ⊢
  push Not at h10
  by_cases h11 : A 1 1 ≠ 0
  · refine ⟨1, 1, by simp [h00, h01, h02, h10, h11], ?_⟩
    intro k l h; fin_cases k <;> fin_cases l <;> simp [h00, h01, h02, h10] at h ⊢
  push Not at h11
  by_cases h12 : A 1 2 ≠ 0
  · refine ⟨1, 2, by simp [h00, h01, h02, h10, h11, h12], ?_⟩
    intro k l h; fin_cases k <;> fin_cases l <;> simp [h00, h01, h02, h10, h11] at h ⊢
  push Not at h12
  by_cases h20 : A 2 0 ≠ 0
  · refine ⟨2, 0, by simp [h00, h01, h02, h10, h11, h12, h20], ?_⟩
    intro k l h; fin_cases k <;> fin_cases l <;> simp [h00, h01, h02, h10, h11, h12] at h ⊢
  push Not at h20
  by_cases h21 : A 2 1 ≠ 0
  · refine ⟨2, 1, by simp [h00, h01, h02, h10, h11, h12, h20, h21], ?_⟩
    intro k l h; fin_cases k <;> fin_cases l <;> simp [h00, h01, h02, h10, h11, h12, h20] at h ⊢
  push Not at h21
  have h22 : A 2 2 ≠ 0 := by simpa [h00, h01, h02, h10, h11, h12, h20, h21] using hfnz
  refine ⟨2, 2, by simp [h00, h01, h02, h10, h11, h12, h20, h21, inv_mul_cancel₀ h22], ?_⟩
  intro k l h; fin_cases k <;> fin_cases l <;> simp [h00, h01, h02, h10, h11, h12, h20, h21] at h ⊢

private lemma firstNonzeroVal_smul_of_isNormalized [DecidableEq K] {A : ConicMatrix K}
    (hN : IsNormalized A) {c : K} (hc : c ≠ 0) :
    firstNonzeroVal (c • A) = c := by
  rcases hN with ⟨i, j, hij, hlt⟩
  match i, j, hij, hlt with
  | 0, 0, hij, _ => simp [firstNonzeroVal, hij, hc]
  | 0, 1, hij, hlt => simp [firstNonzeroVal, hij, hc, hlt 0 0 (by decide)]
  | 0, 2, hij, hlt => simp [firstNonzeroVal, hij, hc, hlt 0 0 (by decide), hlt 0 1 (by decide)]
  | 1, 0, hij, hlt =>
    simp [firstNonzeroVal, hij, hc, hlt 0 0 (by decide), hlt 0 1 (by decide), hlt 0 2 (by decide)]
  | 1, 1, hij, hlt =>
    simp [firstNonzeroVal, hij, hc, hlt 0 0 (by decide), hlt 0 1 (by decide), hlt 0 2 (by decide),
      hlt 1 0 (by decide)]
  | 1, 2, hij, hlt =>
    simp [firstNonzeroVal, hij, hc, hlt 0 0 (by decide), hlt 0 1 (by decide), hlt 0 2 (by decide),
      hlt 1 0 (by decide), hlt 1 1 (by decide)]
  | 2, 0, hij, hlt =>
    simp [firstNonzeroVal, hij, hc, hlt 0 0 (by decide), hlt 0 1 (by decide), hlt 0 2 (by decide),
      hlt 1 0 (by decide), hlt 1 1 (by decide), hlt 1 2 (by decide)]
  | 2, 1, hij, hlt =>
    simp [firstNonzeroVal, hij, hc, hlt 0 0 (by decide), hlt 0 1 (by decide), hlt 0 2 (by decide),
      hlt 1 0 (by decide), hlt 1 1 (by decide), hlt 1 2 (by decide), hlt 2 0 (by decide)]
  | 2, 2, hij, hlt =>
    simp [firstNonzeroVal, hij, hlt 0 0 (by decide), hlt 0 1 (by decide), hlt 0 2 (by decide),
      hlt 1 0 (by decide), hlt 1 1 (by decide), hlt 1 2 (by decide), hlt 2 0 (by decide),
      hlt 2 1 (by decide)]

private lemma smul_eq_smul_of_isNormalized [DecidableEq K] {A1 A2 : ConicMatrix K}
    (h1 : IsNormalized A1) (h2 : IsNormalized A2) {c1 c2 : K} (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0)
    (heq : c1 • A1 = c2 • A2) : c1 = c2 ∧ A1 = A2 := by
  have hc : c1 = c2 := by
    have := congrArg firstNonzeroVal heq
    rw [firstNonzeroVal_smul_of_isNormalized h1 hc1,
      firstNonzeroVal_smul_of_isNormalized h2 hc2] at this
    exact this
  subst hc
  exact ⟨rfl, smul_right_injective (ConicMatrix K) hc1 heq⟩

lemma meetsTransversely_smul_left {A B : ConicMatrix K} {c : K} (hc : c ≠ 0) :
    MeetsTransversely (c • A) B ↔ MeetsTransversely A B := by
  have hφc : algebraMap K (AlgebraicClosure K) c ≠ 0 :=
    (map_ne_zero_iff (algebraMap K (AlgebraicClosure K))
      (algebraMap K (AlgebraicClosure K)).injective).2 hc
  have hmap : (c • A).map (algebraMap K (AlgebraicClosure K)) =
      algebraMap K (AlgebraicClosure K) c • A.map (algebraMap K (AlgebraicClosure K)) := by
    ext i j; simp
  dsimp only [MeetsTransversely]
  rw [hmap]
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Pi.smul_apply]
  constructor <;> intro h x hx hAx hBx
  · have hAx' : algebraMap K (AlgebraicClosure K) c *
        dotProduct x (A.map (algebraMap K (AlgebraicClosure K)) *ᵥ x) = 0 := by
      rw [hAx, mul_zero]
    obtain ⟨i, j, hij⟩ := h x hx hAx' hBx
    refine ⟨i, j, ?_⟩
    intro heq; apply hij; linear_combination algebraMap K (AlgebraicClosure K) c * heq
  · have hAx' : dotProduct x (A.map (algebraMap K (AlgebraicClosure K)) *ᵥ x) = 0 :=
      (mul_eq_zero.1 hAx).resolve_left hφc
    obtain ⟨i, j, hij⟩ := h x hx hAx' hBx
    refine ⟨i, j, ?_⟩
    intro heq; apply hij
    have : algebraMap K (AlgebraicClosure K) c *
        ((A.map (algebraMap K (AlgebraicClosure K)) *ᵥ x) i *
          (B.map (algebraMap K (AlgebraicClosure K)) *ᵥ x) j -
         (A.map (algebraMap K (AlgebraicClosure K)) *ᵥ x) j *
          (B.map (algebraMap K (AlgebraicClosure K)) *ᵥ x) i) = 0 := by
      linear_combination heq
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hφc)

lemma meetsTransversely_smul_right {A B : ConicMatrix K} {c : K} (hc : c ≠ 0) :
    MeetsTransversely A (c • B) ↔ MeetsTransversely A B := by
  have hφc : algebraMap K (AlgebraicClosure K) c ≠ 0 :=
    (map_ne_zero_iff (algebraMap K (AlgebraicClosure K))
      (algebraMap K (AlgebraicClosure K)).injective).2 hc
  have hmap : (c • B).map (algebraMap K (AlgebraicClosure K)) =
      algebraMap K (AlgebraicClosure K) c • B.map (algebraMap K (AlgebraicClosure K)) := by
    ext i j; simp
  dsimp only [MeetsTransversely]
  rw [hmap]
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Pi.smul_apply]
  constructor <;> intro h x hx hAx hBx
  · have hBx' : algebraMap K (AlgebraicClosure K) c *
        dotProduct x (B.map (algebraMap K (AlgebraicClosure K)) *ᵥ x) = 0 := by
      rw [hBx, mul_zero]
    obtain ⟨i, j, hij⟩ := h x hx hAx hBx'
    refine ⟨i, j, ?_⟩
    intro heq; apply hij; linear_combination algebraMap K (AlgebraicClosure K) c * heq
  · have hBx' : dotProduct x (B.map (algebraMap K (AlgebraicClosure K)) *ᵥ x) = 0 :=
      (mul_eq_zero.1 hBx).resolve_left hφc
    obtain ⟨i, j, hij⟩ := h x hx hAx hBx'
    refine ⟨i, j, ?_⟩
    intro heq; apply hij
    have : algebraMap K (AlgebraicClosure K) c *
        ((A.map (algebraMap K (AlgebraicClosure K)) *ᵥ x) i *
          (B.map (algebraMap K (AlgebraicClosure K)) *ᵥ x) j -
         (A.map (algebraMap K (AlgebraicClosure K)) *ᵥ x) j *
          (B.map (algebraMap K (AlgebraicClosure K)) *ᵥ x) i) = 0 := by
      linear_combination heq
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hφc)

lemma not_proportional_iff {L : Type*} [Field L] {u v : Fin 3 → L} (hu : u ≠ 0) :
    (∃ i j : Fin 3, u i * v j ≠ u j * v i) ↔ ∀ r : L, v ≠ r • u := by
  constructor
  · rintro ⟨i, j, hij⟩ r rfl
    apply hij; simp; ring
  · intro h
    by_contra hnone
    push Not at hnone
    have ⟨i0, hi0⟩ : ∃ i0 : Fin 3, u i0 ≠ 0 := by
      by_contra hall; push Not at hall; exact hu (funext hall)
    apply h (v i0 / u i0)
    ext j
    have hij := hnone i0 j
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [hi0]
    linear_combination hij

private lemma meetsTransversely_congruent_aux {L : Type*} [Field L]
    (Abar Bbar Pbar PinvBar : Matrix (Fin 3) (Fin 3) L)
    (hPmul : Pbar * PinvBar = 1) (hPinvMul : PinvBar * Pbar = 1)
    (hAdetBar : Abar.det ≠ 0) :
    (∀ x : Fin 3 → L, x ≠ 0 →
      dotProduct x ((Pbarᵀ * Abar * Pbar) *ᵥ x) = 0 →
      dotProduct x ((Pbarᵀ * Bbar * Pbar) *ᵥ x) = 0 →
        ∃ i j : Fin 3,
          ((Pbarᵀ * Abar * Pbar) *ᵥ x) i * ((Pbarᵀ * Bbar * Pbar) *ᵥ x) j ≠
          ((Pbarᵀ * Abar * Pbar) *ᵥ x) j * ((Pbarᵀ * Bbar * Pbar) *ᵥ x) i) ↔
    (∀ x : Fin 3 → L, x ≠ 0 →
      dotProduct x (Abar *ᵥ x) = 0 → dotProduct x (Bbar *ᵥ x) = 0 →
        ∃ i j : Fin 3,
          (Abar *ᵥ x) i * (Bbar *ᵥ x) j ≠ (Abar *ᵥ x) j * (Bbar *ᵥ x) i) := by
  have hPTmul : PinvBarᵀ * Pbarᵀ = 1 := by
    rw [← Matrix.transpose_mul, hPmul, Matrix.transpose_one]
  have hPT_inj : Function.Injective (Pbarᵀ.mulVec) := by
    intro u v huv
    have := congrArg (PinvBarᵀ.mulVec) huv
    simpa [Matrix.mulVec_mulVec, hPTmul] using this
  have hAbar_inj : Function.Injective (Abar.mulVec) := by
    intro u v huv
    have hsub : Abar *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    by_contra hne
    have : ∃ w ≠ 0, Abar *ᵥ w = 0 := ⟨u - v, sub_ne_zero.2 hne, hsub⟩
    exact hAdetBar (Matrix.exists_mulVec_eq_zero_iff.1 this)
  have hmul3 : ∀ (M : Matrix (Fin 3) (Fin 3) L) (x : Fin 3 → L),
      (Pbarᵀ * M * Pbar) *ᵥ x = Pbarᵀ *ᵥ (M *ᵥ (Pbar *ᵥ x)) := by
    intro M x
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hquad : ∀ (M : Matrix (Fin 3) (Fin 3) L) (x : Fin 3 → L),
      dotProduct x ((Pbarᵀ * M * Pbar) *ᵥ x) = dotProduct (Pbar *ᵥ x) (M *ᵥ (Pbar *ᵥ x)) := by
    intro M x
    rw [hmul3, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hcond : ∀ (y : Fin 3 → L), y ≠ 0 →
      ((∃ i j : Fin 3, (Pbarᵀ *ᵥ (Abar *ᵥ y)) i * (Pbarᵀ *ᵥ (Bbar *ᵥ y)) j ≠
          (Pbarᵀ *ᵥ (Abar *ᵥ y)) j * (Pbarᵀ *ᵥ (Bbar *ᵥ y)) i) ↔
       (∃ i j : Fin 3, (Abar *ᵥ y) i * (Bbar *ᵥ y) j ≠ (Abar *ᵥ y) j * (Bbar *ᵥ y) i)) := by
    intro y hy
    have hAy : Abar *ᵥ y ≠ 0 := by
      intro h0; exact hy (hAbar_inj (by simpa using h0))
    have hPAy : Pbarᵀ *ᵥ (Abar *ᵥ y) ≠ 0 := by
      intro h0; exact hAy (hPT_inj (by simpa using h0))
    rw [not_proportional_iff hPAy, not_proportional_iff hAy]
    constructor <;> intro h r hr
    · apply h r
      rw [hr, Matrix.mulVec_smul]
    · apply h r
      apply hPT_inj
      rw [Matrix.mulVec_smul]; exact hr
  constructor
  · intro h y hy hAy hBy
    let x := PinvBar *ᵥ y
    have hPx : Pbar *ᵥ x = y := by simp [x, Matrix.mulVec_mulVec, hPmul]
    have hx : x ≠ 0 := by intro h0; apply hy; rw [← hPx, h0, Matrix.mulVec_zero]
    have h1 : dotProduct x ((Pbarᵀ * Abar * Pbar) *ᵥ x) = 0 := by rw [hquad, hPx]; exact hAy
    have h2 : dotProduct x ((Pbarᵀ * Bbar * Pbar) *ᵥ x) = 0 := by rw [hquad, hPx]; exact hBy
    have hres := h x hx h1 h2
    rw [hmul3 Abar x, hmul3 Bbar x, hPx] at hres
    exact (hcond y hy).1 hres
  · intro h x hx h1 h2
    let y := Pbar *ᵥ x
    have hy : y ≠ 0 := by
      intro h0; apply hx
      have := congrArg (PinvBar.mulVec) h0
      simpa [y, Matrix.mulVec_mulVec, hPinvMul] using this
    rw [hquad] at h1 h2
    have hres := h y hy h1 h2
    rw [hmul3 Abar x, hmul3 Bbar x]
    exact (hcond y hy).2 hres

lemma meetsTransversely_congruent {A B : ConicMatrix K} (hAdet : A.det ≠ 0) (P : GL (Fin 3) K) :
    MeetsTransversely (P.1ᵀ * A * P.1) (P.1ᵀ * B * P.1) ↔ MeetsTransversely A B := by
  have hPmul : P.1.map (algebraMap K (AlgebraicClosure K)) *
      (P⁻¹ : GL (Fin 3) K).1.map (algebraMap K (AlgebraicClosure K)) = 1 := by
    rw [← Matrix.map_mul]; simp
  have hPinvMul : (P⁻¹ : GL (Fin 3) K).1.map (algebraMap K (AlgebraicClosure K)) *
      P.1.map (algebraMap K (AlgebraicClosure K)) = 1 := by
    rw [← Matrix.map_mul]; simp
  have hAdetBar : (A.map (algebraMap K (AlgebraicClosure K))).det ≠ 0 := by
    have hmap : (A.map (algebraMap K (AlgebraicClosure K))).det =
        algebraMap K (AlgebraicClosure K) A.det :=
      (RingHom.map_det (algebraMap K (AlgebraicClosure K)) A).symm
    rw [hmap]
    exact (map_ne_zero_iff (algebraMap K (AlgebraicClosure K))
      (algebraMap K (AlgebraicClosure K)).injective).2 hAdet
  have hAmap : (P.1ᵀ * A * P.1).map (algebraMap K (AlgebraicClosure K)) =
      (P.1.map (algebraMap K (AlgebraicClosure K)))ᵀ *
      A.map (algebraMap K (AlgebraicClosure K)) *
      P.1.map (algebraMap K (AlgebraicClosure K)) := by
    simp [Matrix.map_mul, Matrix.transpose_map]
  have hBmap : (P.1ᵀ * B * P.1).map (algebraMap K (AlgebraicClosure K)) =
      (P.1.map (algebraMap K (AlgebraicClosure K)))ᵀ *
      B.map (algebraMap K (AlgebraicClosure K)) *
      P.1.map (algebraMap K (AlgebraicClosure K)) := by
    simp [Matrix.map_mul, Matrix.transpose_map]
  dsimp only [MeetsTransversely]
  rw [hAmap, hBmap]
  exact meetsTransversely_congruent_aux _ _ _ _ hPmul hPinvMul hAdetBar

lemma pencilDet_smul_left_coeff (A B : ConicMatrix K) (c : K) (k : ℕ) :
    (PencilDet (c • A) B).coeff k = c ^ k * (PencilDet A B).coeff k := by
  have hpoly : PencilDet (c • A) B = (PencilDet A B).comp (C c * X) := by
    unfold PencilDet
    let φ : Polynomial K →+* Polynomial K := Polynomial.compRingHom (C c * X)
    let M : Matrix (Fin 3) (Fin 3) (Polynomial K) := fun i j => X * C (A i j) + C (B i j)
    have hmap : (fun i j : Fin 3 => X * C ((c • A) i j) + C (B i j)) = M.map φ := by
      ext i j : 2
      rw [Matrix.map_apply]
      change X * C (c * A i j) + C (B i j) = (X * C (A i j) + C (B i j)).comp (C c * X)
      simp only [map_mul, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.X_comp,
        Polynomial.C_comp]
      ring
    change Matrix.det (fun i j : Fin 3 => X * C ((c • A) i j) + C (B i j)) = φ M.det
    rw [hmap]
    exact (RingHom.map_det φ M).symm
  rw [hpoly]
  have hcomp : ∀ (p : Polynomial K) (k : ℕ), (p.comp (C c * X)).coeff k = c ^ k * p.coeff k := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      intro k; simp [Polynomial.add_comp, hp, hq, mul_add]
    | monomial n a =>
      intro k
      rw [Polynomial.monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
      by_cases h : k = n
      · subst h; simp [mul_comm]
      · have h' : n ≠ k := Ne.symm h
        simp [h, h']
  exact hcomp (PencilDet A B) k

lemma pencilDet_smul_right_coeff (A B : ConicMatrix K) (c : K) (hc : c ≠ 0) (k : ℕ) (hk : k ≤ 3) :
    (PencilDet A (c • B)).coeff k = c ^ (3 - k) * (PencilDet A B).coeff k := by
  have hpoly : PencilDet A (c • B) = C (c ^ 3) * (PencilDet (c⁻¹ • A) B) := by
    unfold PencilDet
    let M : Matrix (Fin 3) (Fin 3) (Polynomial K) := fun i j => X * C ((c⁻¹ • A) i j) + C (B i j)
    have hmat : (fun i j : Fin 3 => X * C (A i j) + C ((c • B) i j)) = C c • M := by
      ext i j : 2
      rw [Matrix.smul_apply]
      change X * C (A i j) + C (c * B i j) = C c * (X * C (c⁻¹ * A i j) + C (B i j))
      simp only [map_mul]
      have : C c * (X * (C c⁻¹ * C (A i j)) + C (B i j)) =
          X * (C (c * c⁻¹) * C (A i j)) + C c * C (B i j) := by
        rw [map_mul]; ring
      rw [this, mul_inv_cancel₀ hc, map_one, one_mul]
    change Matrix.det (fun i j : Fin 3 => X * C (A i j) + C ((c • B) i j)) = C (c ^ 3) * M.det
    rw [hmat, Matrix.det_smul, Fintype.card_fin, ← map_pow]
  rw [hpoly, Polynomial.coeff_C_mul, pencilDet_smul_left_coeff]
  have hpow : c ^ 3 * (c⁻¹) ^ k = c ^ (3 - k) := by
    rw [inv_pow]
    have hsplit : c ^ 3 = c ^ (3 - k) * c ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk]
    rw [hsplit]
    field_simp [pow_ne_zero k hc]
  rw [← mul_assoc, hpow]

lemma triangleCondition_smul_left {A B : ConicMatrix K} {c : K} (hc : c ≠ 0) :
    TriangleCondition (c • A) B ↔ TriangleCondition A B := by
  simp only [TriangleCondition, pencilDet_smul_left_coeff]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  constructor <;> intro h
  · have : c ^ 2 * (4 * (PencilDet A B).coeff 0 * (PencilDet A B).coeff 2 -
        (PencilDet A B).coeff 1 ^ 2) = 0 := by linear_combination h
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hc2)
  · linear_combination c ^ 2 * h

lemma triangleCondition_smul_right {A B : ConicMatrix K} {c : K} (hc : c ≠ 0) :
    TriangleCondition A (c • B) ↔ TriangleCondition A B := by
  simp only [TriangleCondition,
    pencilDet_smul_right_coeff A B c hc 0 (by decide),
    pencilDet_smul_right_coeff A B c hc 1 (by decide),
    pencilDet_smul_right_coeff A B c hc 2 (by decide)]
  have hc4 : c ^ 4 ≠ 0 := pow_ne_zero 4 hc
  constructor <;> intro h
  · have : c ^ 4 * (4 * (PencilDet A B).coeff 0 * (PencilDet A B).coeff 2 -
        (PencilDet A B).coeff 1 ^ 2) = 0 := by linear_combination h
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hc4)
  · linear_combination c ^ 4 * h

lemma pencilDet_congruent (A B : ConicMatrix K) (P : ConicMatrix K) :
    PencilDet (Pᵀ * A * P) (Pᵀ * B * P) = C (P.det ^ 2) * PencilDet A B := by
  unfold PencilDet
  let Pm : Matrix (Fin 3) (Fin 3) (Polynomial K) := P.map C
  let M : Matrix (Fin 3) (Fin 3) (Polynomial K) := fun i j => X * C (A i j) + C (B i j)
  let N : Matrix (Fin 3) (Fin 3) (Polynomial K) :=
    fun i j => X * C ((Pᵀ * A * P) i j) + C ((Pᵀ * B * P) i j)
  have hmat : N = Pmᵀ * M * Pm := by
    have h1 : M = (X : Polynomial K) • A.map C + B.map C := by
      ext i j : 2; simp only [M, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    have h2 : N = (X : Polynomial K) • (Pᵀ * A * P).map C + (Pᵀ * B * P).map C := by
      ext i j : 2; simp only [N, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    rw [h1, h2]
    simp only [Pm, Matrix.map_mul, Matrix.transpose_map, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  change N.det = C (P.det ^ 2) * M.det
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hPdet : Pm.det = C P.det := (RingHom.map_det Polynomial.C P).symm
  rw [hPdet, map_pow]; ring

lemma triangleCondition_congruent {A B : ConicMatrix K} (P : GL (Fin 3) K) :
    TriangleCondition (P.1ᵀ * A * P.1) (P.1ᵀ * B * P.1) ↔ TriangleCondition A B := by
  simp only [TriangleCondition, pencilDet_congruent, Polynomial.coeff_C_mul]
  have hdet : (P.1.det ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (pow_ne_zero 2 (Matrix.GeneralLinearGroup.det_ne_zero P))
  constructor <;> intro h
  · have : (P.1.det ^ 2) ^ 2 * (4 * (PencilDet A B).coeff 0 * (PencilDet A B).coeff 2 -
        (PencilDet A B).coeff 1 ^ 2) = 0 := by linear_combination h
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hdet)
  · linear_combination (P.1.det ^ 2) ^ 2 * h

end NormalizationAndInvariance

/-! ## Section 3: Transversality at A = 1 iff cubic discriminant is nonzero -/

section TransversalityAndDiscriminant

def cubicDisc {R : Type*} [CommRing R] (t1 t2 t3 : R) : R :=
  t1 ^ 2 * t2 ^ 2 - 4 * t2 ^ 3 - 4 * t1 ^ 3 * t3 - 27 * t3 ^ 2 + 18 * t1 * t2 * t3

noncomputable def cubicPoly {R : Type*} [CommRing R] (t1 t2 t3 : R) : Polynomial R :=
  X ^ 3 + C t1 * X ^ 2 + C t2 * X + C t3

lemma cubicPoly_coeff {R : Type*} [CommRing R] (t1 t2 t3 : R) :
    (cubicPoly t1 t2 t3).coeff 3 = 1 ∧
    (cubicPoly t1 t2 t3).coeff 2 = t1 ∧
    (cubicPoly t1 t2 t3).coeff 1 = t2 ∧
    (cubicPoly t1 t2 t3).coeff 0 = t3 := by
  simp [cubicPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]

lemma pencilDet_one_eq {K : Type*} [Field K] (B : ConicMatrix K) :
    PencilDet 1 B =
      cubicPoly (B 0 0 + B 1 1 + B 2 2)
        ((B 0 0 * B 1 1 - B 0 1 * B 1 0) + (B 0 0 * B 2 2 - B 0 2 * B 2 0) +
         (B 1 1 * B 2 2 - B 1 2 * B 2 1))
        B.det := by
  unfold PencilDet cubicPoly
  let M : Matrix (Fin 3) (Fin 3) (Polynomial K) :=
    fun i j => X * C ((1 : ConicMatrix K) i j) + C (B i j)
  change M.det = _
  rw [Matrix.det_fin_three M, Matrix.det_fin_three B]
  simp only [M, Matrix.one_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq, map_one, map_zero,
    mul_one, mul_zero, zero_add, map_add, map_sub, map_mul]
  ring

lemma pencilDet_one_eq_neg_charpoly {K : Type*} [Field K] (B : ConicMatrix K) :
    PencilDet 1 B = (-B).charpoly := by
  unfold PencilDet Matrix.charpoly Matrix.charmatrix
  congr 1
  ext i j
  by_cases h : i = j
  · subst h; simp [sub_eq_add_neg]
  · simp [h, sub_eq_add_neg]

lemma charpoly_eq_cubic {K : Type*} [Field K] (M : ConicMatrix K) :
    M.charpoly = cubicPoly (M.charpoly.coeff 2) (M.charpoly.coeff 1) (M.charpoly.coeff 0) := by
  have h1 : M.charpoly = PencilDet 1 (-M) := by
    rw [pencilDet_one_eq_neg_charpoly, neg_neg]
  rw [h1, pencilDet_one_eq]
  set a1 := (-M) 0 0 + (-M) 1 1 + (-M) 2 2
  set a2 := ((-M) 0 0 * (-M) 1 1 - (-M) 0 1 * (-M) 1 0) +
    ((-M) 0 0 * (-M) 2 2 - (-M) 0 2 * (-M) 2 0) +
    ((-M) 1 1 * (-M) 2 2 - (-M) 1 2 * (-M) 2 1)
  set a3 := (-M).det
  rcases cubicPoly_coeff a1 a2 a3 with ⟨-, hc2, hc1, hc0⟩
  rw [hc2, hc1, hc0]

private lemma symm_adjugate_trace_identity {R : Type*} [CommRing R]
    (M : Matrix (Fin 3) (Fin 3) R) (hS : M.IsSymm) (x : Fin 3 → R) (hx : M *ᵥ x = 0)
    (k : Fin 3) :
    (x k) ^ 2 * (adjugate M).trace = (adjugate M) k k * dotProduct x x := by
  have h10 : M 1 0 = M 0 1 := hS.apply 0 1
  have h20 : M 2 0 = M 0 2 := hS.apply 0 2
  have h21 : M 2 1 = M 1 2 := hS.apply 1 2
  have h0 : M 0 0 * x 0 + M 0 1 * x 1 + M 0 2 * x 2 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hx 0
  have h1 : M 0 1 * x 0 + M 1 1 * x 1 + M 1 2 * x 2 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h10] using congrFun hx 1
  have h2 : M 0 2 * x 0 + M 1 2 * x 1 + M 2 2 * x 2 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h20, h21] using congrFun hx 2
  have hadj00 : adjugate M 0 0 = M 1 1 * M 2 2 - M 1 2 ^ 2 := by
    simp [Matrix.adjugate_fin_three, h21]; ring
  have hadj11 : adjugate M 1 1 = M 0 0 * M 2 2 - M 0 2 ^ 2 := by
    simp [Matrix.adjugate_fin_three, h20]; ring
  have hadj22 : adjugate M 2 2 = M 0 0 * M 1 1 - M 0 1 ^ 2 := by
    simp [Matrix.adjugate_fin_three, h10]; ring
  have htr : (adjugate M).trace = adjugate M 0 0 + adjugate M 1 1 + adjugate M 2 2 := by
    simp [Matrix.trace, Fin.sum_univ_three]
  have hdot : dotProduct x x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three, sq]
  rw [htr, hdot]
  match k with
  | 0 =>
    rw [hadj00, hadj11, hadj22]
    linear_combination ((M 1 1 + M 2 2) * x 0) * h0 +
      (-M 0 1 * x 0 - M 2 2 * x 1 + M 1 2 * x 2) * h1 +
      (-M 0 2 * x 0 + M 1 2 * x 1 - M 1 1 * x 2) * h2
  | 1 =>
    rw [hadj00, hadj11, hadj22]
    linear_combination (-M 2 2 * x 0 - M 0 1 * x 1 + M 0 2 * x 2) * h0 +
      ((M 0 0 + M 2 2) * x 1) * h1 +
      (M 0 2 * x 0 - M 1 2 * x 1 - M 0 0 * x 2) * h2
  | 2 =>
    rw [hadj00, hadj11, hadj22]
    linear_combination (-M 1 1 * x 0 + M 0 1 * x 1 - M 0 2 * x 2) * h0 +
      (M 0 1 * x 0 - M 0 0 * x 1 - M 1 2 * x 2) * h1 +
      ((M 0 0 + M 1 1) * x 2) * h2

private lemma symm_adjugate_sq_eq_mul {R : Type*} [CommRing R]
    (M : Matrix (Fin 3) (Fin 3) R) (hS : M.IsSymm) (hdet : M.det = 0) (i j : Fin 3) :
    (adjugate M i j) ^ 2 = adjugate M i i * adjugate M j j := by
  have h10 : M 1 0 = M 0 1 := hS.apply 0 1
  have h20 : M 2 0 = M 0 2 := hS.apply 0 2
  have h21 : M 2 1 = M 1 2 := hS.apply 1 2
  have hd : M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 ^ 2 - M 0 1 ^ 2 * M 2 2 +
      2 * M 0 1 * M 0 2 * M 1 2 - M 0 2 ^ 2 * M 1 1 = 0 := by
    rw [Matrix.det_fin_three] at hdet
    simp only [h10, h20, h21] at hdet
    linear_combination hdet
  match i, j with
  | 0, 0 => simp [Matrix.adjugate_fin_three, h10, h20, h21]; ring
  | 0, 1 => simp [Matrix.adjugate_fin_three, h10, h20, h21]; linear_combination -M 2 2 * hd
  | 0, 2 => simp [Matrix.adjugate_fin_three, h10, h20, h21]; linear_combination -M 1 1 * hd
  | 1, 0 => simp [Matrix.adjugate_fin_three, h10, h20, h21]; linear_combination -M 2 2 * hd
  | 1, 1 => simp [Matrix.adjugate_fin_three, h10, h20, h21]; ring
  | 1, 2 => simp [Matrix.adjugate_fin_three, h10, h20, h21]; linear_combination -M 0 0 * hd
  | 2, 0 => simp [Matrix.adjugate_fin_three, h10, h20, h21]; linear_combination -M 1 1 * hd
  | 2, 1 => simp [Matrix.adjugate_fin_three, h10, h20, h21]; linear_combination -M 0 0 * hd
  | 2, 2 => simp [Matrix.adjugate_fin_three, h10, h20, h21]; ring

private lemma minor2_eq_zero_of_adjugate_eq_zero {R : Type*} [CommRing R]
    (M : Matrix (Fin 3) (Fin 3) R) (hadj0 : adjugate M = 0) (a b c d : Fin 3) :
    M a b * M c d = M c b * M a d := by
  have he : ∀ i j : Fin 3, adjugate M i j = 0 := fun i j => by
    simpa using congrFun (congrFun hadj0 i) j
  have h00 : M 1 1 * M 2 2 = M 1 2 * M 2 1 := by
    have h := he 0 0; simp [Matrix.adjugate_fin_three] at h; linear_combination h
  have h01 : M 0 1 * M 2 2 = M 0 2 * M 2 1 := by
    have h := he 0 1; simp [Matrix.adjugate_fin_three] at h; linear_combination -h
  have h02 : M 0 1 * M 1 2 = M 0 2 * M 1 1 := by
    have h := he 0 2; simp [Matrix.adjugate_fin_three] at h; linear_combination h
  have h10 : M 1 0 * M 2 2 = M 1 2 * M 2 0 := by
    have h := he 1 0; simp [Matrix.adjugate_fin_three] at h; linear_combination -h
  have h11 : M 0 0 * M 2 2 = M 0 2 * M 2 0 := by
    have h := he 1 1; simp [Matrix.adjugate_fin_three] at h; linear_combination h
  have h12 : M 0 0 * M 1 2 = M 0 2 * M 1 0 := by
    have h := he 1 2; simp [Matrix.adjugate_fin_three] at h; linear_combination -h
  have h20 : M 1 0 * M 2 1 = M 1 1 * M 2 0 := by
    have h := he 2 0; simp [Matrix.adjugate_fin_three] at h; linear_combination h
  have h21 : M 0 0 * M 2 1 = M 0 1 * M 2 0 := by
    have h := he 2 1; simp [Matrix.adjugate_fin_three] at h; linear_combination -h
  have h22 : M 0 0 * M 1 1 = M 0 1 * M 1 0 := by
    have h := he 2 2; simp [Matrix.adjugate_fin_three] at h; linear_combination h
  have hless : ∀ (x z y w : Fin 3), x < z → y < w → M x y * M z w = M z y * M x w := by
    intro x z y w hxz hyw
    have hfin3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases hfin3 x with rfl | rfl | rfl <;> rcases hfin3 z with rfl | rfl | rfl
    all_goals try exact absurd hxz (by decide)
    all_goals
      rcases hfin3 y with rfl | rfl | rfl <;> rcases hfin3 w with rfl | rfl | rfl
    all_goals try exact absurd hyw (by decide)
    · linear_combination h22
    · linear_combination h12
    · linear_combination h02
    · linear_combination h21
    · linear_combination h11
    · linear_combination h01
    · linear_combination h20
    · linear_combination h10
    · linear_combination h00
  rcases lt_trichotomy a c with hac | rfl | hca
  · rcases lt_trichotomy b d with hbd | rfl | hdb
    · exact hless a c b d hac hbd
    · ring
    · have h := hless a c d b hac hdb
      linear_combination -h
  · ring
  · rcases lt_trichotomy b d with hbd | rfl | hdb
    · exact (hless c a b d hca hbd).symm
    · ring
    · have h := hless c a d b hca hdb
      linear_combination h

private lemma cubic_splits_algClosed {L : Type*} [Field L] [IsAlgClosed L] (t1 t2 t3 : L) :
    ∃ r1 r2 r3 : L,
      cubicPoly t1 t2 t3 = (X - C r1) * (X - C r2) * (X - C r3) := by
  let p : Polynomial L := cubicPoly t1 t2 t3
  have hp_deg : p.degree = 3 := by
    change (X ^ 3 + C t1 * X ^ 2 + C t2 * X + C t3).degree = 3
    compute_degree!
  have hp_ne : p.degree ≠ 0 := by rw [hp_deg]; decide
  obtain ⟨r1, hr1⟩ := IsAlgClosed.exists_root p hp_ne
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.2 hr1
  have hp_monic : p.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, Polynomial.natDegree_eq_of_degree_eq_some hp_deg]
    exact (cubicPoly_coeff t1 t2 t3).1
  have hq_monic : q.Monic := by
    rw [hq] at hp_monic
    exact (Polynomial.monic_X_sub_C r1).of_mul_monic_left hp_monic
  have hq_deg : q.degree = 2 := by
    have hq0 : q ≠ 0 := hq_monic.ne_zero
    have h1 := congrArg Polynomial.degree hq
    rw [hp_deg, Polynomial.degree_mul, Polynomial.degree_X_sub_C] at h1
    cases hqd : q.degree with
    | bot => exact absurd (Polynomial.degree_eq_bot.1 hqd) hq0
    | coe n =>
      rw [hqd] at h1
      have hn1 : (1 : ℕ) + n = 3 := WithBot.coe_injective (by simpa using h1.symm)
      have hn : n = 2 := by omega
      rw [hn]; rfl
  obtain ⟨r2, hr2⟩ := IsAlgClosed.exists_root q (by rw [hq_deg]; decide)
  obtain ⟨l, hl⟩ := Polynomial.dvd_iff_isRoot.2 hr2
  have hl_monic : l.Monic := by
    rw [hl] at hq_monic
    exact (Polynomial.monic_X_sub_C r2).of_mul_monic_left hq_monic
  have hl_deg : l.natDegree = 1 := by
    have hl0 : l ≠ 0 := hl_monic.ne_zero
    have h1 := congrArg Polynomial.degree hl
    rw [hq_deg, Polynomial.degree_mul, Polynomial.degree_X_sub_C] at h1
    cases hld : l.degree with
    | bot => exact absurd (Polynomial.degree_eq_bot.1 hld) hl0
    | coe n =>
      rw [hld] at h1
      have hn1 : (1 : ℕ) + n = 2 := WithBot.coe_injective (by simpa using h1.symm)
      have hn : n = 1 := by omega
      exact Polynomial.natDegree_eq_of_degree_eq_some (by rw [hld, hn]; rfl)
  have hl_eq : l = X - C (-l.coeff 0) := by
    have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hl_deg)
    have hlc : l.coeff 1 = 1 := by
      rw [← hl_deg]; exact hl_monic.leadingCoeff
    rw [hlc, map_one, one_mul] at hlin
    rw [map_neg, sub_neg_eq_add]
    exact hlin
  refine ⟨r1, r2, -l.coeff 0, ?_⟩
  change p = (X - C r1) * (X - C r2) * (X - C (-l.coeff 0))
  conv_lhs => rw [hq, hl, hl_eq, ← mul_assoc]

private lemma cubicDisc_eq_zero_iff_exists_double_root {K : Type*} [Field K] (t1 t2 t3 : K) :
    cubicDisc t1 t2 t3 = 0 ↔
      let P : Polynomial (AlgebraicClosure K) :=
        cubicPoly (algebraMap K (AlgebraicClosure K) t1)
          (algebraMap K (AlgebraicClosure K) t2)
          (algebraMap K (AlgebraicClosure K) t3)
      ∃ r : AlgebraicClosure K, P.eval r = 0 ∧ P.derivative.eval r = 0 := by
  let L := AlgebraicClosure K
  let φ := algebraMap K L
  obtain ⟨r1, r2, r3, hsplit⟩ := cubic_splits_algClosed (φ t1) (φ t2) (φ t3)
  let P : Polynomial L := cubicPoly (φ t1) (φ t2) (φ t3)
  have hP : P = (X - C r1) * (X - C r2) * (X - C r3) := hsplit
  have hP_exp : (X - C r1) * (X - C r2) * (X - C r3) =
      cubicPoly (-(r1 + r2 + r3)) (r1 * r2 + r2 * r3 + r3 * r1) (-(r1 * r2 * r3)) := by
    simp only [cubicPoly, map_neg, map_add, map_mul]; ring
  have ht1 : φ t1 = -(r1 + r2 + r3) := by
    have h := congrArg (fun p => p.coeff 2) (hP.trans hP_exp)
    rw [(cubicPoly_coeff _ _ _).2.1, (cubicPoly_coeff _ _ _).2.1] at h
    exact h
  have ht2 : φ t2 = r1 * r2 + r2 * r3 + r3 * r1 := by
    have h := congrArg (fun p => p.coeff 1) (hP.trans hP_exp)
    rw [(cubicPoly_coeff _ _ _).2.2.1, (cubicPoly_coeff _ _ _).2.2.1] at h
    exact h
  have ht3 : φ t3 = -(r1 * r2 * r3) := by
    have h := congrArg (fun p => p.coeff 0) (hP.trans hP_exp)
    rw [(cubicPoly_coeff _ _ _).2.2.2, (cubicPoly_coeff _ _ _).2.2.2] at h
    exact h
  have hdisc : φ (cubicDisc t1 t2 t3) = ((r1 - r2) * (r2 - r3) * (r3 - r1)) ^ 2 := by
    simp only [cubicDisc, map_add, map_sub, map_mul, map_pow, map_ofNat]
    rw [ht1, ht2, ht3]; ring
  have hderiv : P.derivative =
      (X - C r2) * (X - C r3) + (X - C r1) * (X - C r3) + (X - C r1) * (X - C r2) := by
    rw [hP]
    simp [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C]
    ring
  change cubicDisc t1 t2 t3 = 0 ↔ ∃ r : L, P.eval r = 0 ∧ P.derivative.eval r = 0
  constructor
  · intro h0
    have h0' : ((r1 - r2) * (r2 - r3) * (r3 - r1)) ^ 2 = 0 := by
      rw [← hdisc, h0, map_zero]
    have hprod : (r1 - r2) * (r2 - r3) * (r3 - r1) = 0 := sq_eq_zero_iff.1 h0'
    rcases mul_eq_zero.1 hprod with h12 | h31
    · rcases mul_eq_zero.1 h12 with h12' | h23
      · refine ⟨r1, ?_, ?_⟩
        · rw [hP]; simp
        · rw [hderiv]; simp [sub_eq_zero.1 h12']
      · refine ⟨r2, ?_, ?_⟩
        · rw [hP]; simp
        · rw [hderiv]; simp [sub_eq_zero.1 h23]
    · refine ⟨r3, ?_, ?_⟩
      · rw [hP]; simp
      · rw [hderiv]; simp [sub_eq_zero.1 h31]
  · rintro ⟨r, hr, hdr⟩
    rw [hP] at hr
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hr
    rw [hderiv] at hdr
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at hdr
    have hprod0 : (r1 - r2) * (r2 - r3) * (r3 - r1) = 0 := by
      rcases mul_eq_zero.1 hr with h12 | hr3
      · rcases mul_eq_zero.1 h12 with hr1 | hr2
        · have heq : r = r1 := sub_eq_zero.1 hr1
          subst heq
          have : (r - r2) * (r - r3) = 0 := by linear_combination hdr
          rcases mul_eq_zero.1 this with h | h
          · rw [h]; ring
          · have : r3 - r = 0 := by linear_combination -h
            rw [this]; ring
        · have heq : r = r2 := sub_eq_zero.1 hr2
          subst heq
          have : (r - r1) * (r - r3) = 0 := by linear_combination hdr
          rcases mul_eq_zero.1 this with h | h
          · have : r1 - r = 0 := by linear_combination -h
            rw [this]; ring
          · rw [h]; ring
      · have heq : r = r3 := sub_eq_zero.1 hr3
        subst heq
        have : (r - r1) * (r - r2) = 0 := by linear_combination hdr
        rcases mul_eq_zero.1 this with h | h
        · rw [h]; ring
        · have : r2 - r = 0 := by linear_combination -h
          rw [this]; ring
    apply φ.injective
    rw [map_zero, hdisc, hprod0, zero_pow (by decide)]

private lemma exists_isotropic_in_span2 {L : Type*} [Field L] [IsAlgClosed L]
    (u v : Fin 3 → L) (hli : ∀ a b : L, a • u + b • v = 0 → a = 0 ∧ b = 0) :
    ∃ x : Fin 3 → L, x ≠ 0 ∧ dotProduct x x = 0 ∧ ∃ a b : L, x = a • u + b • v := by
  by_cases hu : dotProduct u u = 0
  · refine ⟨u, ?_, hu, 1, 0, by simp⟩
    intro h0; exact one_ne_zero (hli 1 0 (by simp [h0])).1
  let p : Polynomial L :=
    C (dotProduct u u) * X ^ 2 + C (2 * dotProduct u v) * X + C (dotProduct v v)
  have hp_deg : p.degree = 2 := by
    change (C (dotProduct u u) * X ^ 2 + C (2 * dotProduct u v) * X + C (dotProduct v v)).degree = 2
    compute_degree!
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p (by rw [hp_deg]; decide)
  refine ⟨a • u + (1 : L) • v, ?_, ?_, a, 1, rfl⟩
  · intro h0; exact one_ne_zero (hli a 1 h0).2
  · have hdot : dotProduct (a • u + (1 : L) • v) (a • u + (1 : L) • v) =
        dotProduct u u * a ^ 2 + 2 * dotProduct u v * a + dotProduct v v := by
      simp [dotProduct, Fin.sum_univ_three]; ring
    rw [hdot]
    simpa [p, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X] using ha

lemma meetsTransversely_one_iff_cubicDisc_ne_zero {K : Type*} [Field K]
    (B : ConicMatrix K) (hS : B.IsSymm) :
    MeetsTransversely 1 B ↔
      cubicDisc ((PencilDet 1 B).coeff 2) ((PencilDet 1 B).coeff 1) ((PencilDet 1 B).coeff 0) ≠ 0 := by
  let L := AlgebraicClosure K
  let φ := algebraMap K L
  let Bbar : Matrix (Fin 3) (Fin 3) L := B.map φ
  have hSbar : Bbar.IsSymm := by
    change (B.map φ)ᵀ = B.map φ
    rw [← Matrix.transpose_map, hS.eq]
  set t1 := (PencilDet 1 B).coeff 2
  set t2 := (PencilDet 1 B).coeff 1
  set t3 := (PencilDet 1 B).coeff 0
  have ht1 : t1 = B 0 0 + B 1 1 + B 2 2 := by
    change (PencilDet 1 B).coeff 2 = _
    rw [pencilDet_one_eq]; exact (cubicPoly_coeff _ _ _).2.1
  have ht2 : t2 = (B 0 0 * B 1 1 - B 0 1 * B 1 0) + (B 0 0 * B 2 2 - B 0 2 * B 2 0) +
      (B 1 1 * B 2 2 - B 1 2 * B 2 1) := by
    change (PencilDet 1 B).coeff 1 = _
    rw [pencilDet_one_eq]; exact (cubicPoly_coeff _ _ _).2.2.1
  have ht3 : t3 = B.det := by
    change (PencilDet 1 B).coeff 0 = _
    rw [pencilDet_one_eq]; exact (cubicPoly_coeff _ _ _).2.2.2
  let P : Polynomial L := cubicPoly (φ t1) (φ t2) (φ t3)
  have hPeval : ∀ r : L, P.eval r = (Bbar + r • (1 : Matrix (Fin 3) (Fin 3) L)).det := by
    intro r
    simp only [P, cubicPoly, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, ht1, ht2, ht3,
      Matrix.det_fin_three, map_add, map_sub, map_mul, Bbar, Matrix.add_apply, Matrix.map_apply,
      Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq, smul_eq_mul,
      mul_one, mul_zero, add_zero]
    ring
  have hPderiv : ∀ r : L,
      P.derivative.eval r = (adjugate (Bbar + r • (1 : Matrix (Fin 3) (Fin 3) L))).trace := by
    intro r
    have hdP : P.derivative = C 3 * X ^ 2 + C (2 * φ t1) * X + C (φ t2) := by
      simp [P, cubicPoly, Polynomial.derivative_add, Polynomial.derivative_mul,
        Polynomial.derivative_pow, Polynomial.derivative_C, Polynomial.derivative_X]
      ring
    rw [hdP]
    simp [ht1, ht2, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three,
      Matrix.adjugate_fin_three, Bbar]
    ring
  rw [← not_iff_not, not_ne_iff, cubicDisc_eq_zero_iff_exists_double_root]
  have h1bar : (1 : ConicMatrix K).map (algebraMap K (AlgebraicClosure K)) =
      (1 : Matrix (Fin 3) (Fin 3) L) := by
    ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  dsimp only [MeetsTransversely]
  rw [h1bar]
  simp only [Matrix.one_mulVec]
  constructor
  · intro hnot
    push Not at hnot
    rcases hnot with ⟨x, hx, hxx, _, hprop⟩
    have ⟨k, hk⟩ : ∃ k : Fin 3, x k ≠ 0 := by
      by_contra hall; push Not at hall; exact hx (funext hall)
    let r : L := -((Bbar *ᵥ x) k / x k)
    let M : Matrix (Fin 3) (Fin 3) L := Bbar + r • (1 : Matrix (Fin 3) (Fin 3) L)
    have hMS : M.IsSymm := by
      change (Bbar + r • 1)ᵀ = Bbar + r • 1
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hSbar.eq]
    have hMx : M *ᵥ x = 0 := by
      ext j
      have hkj : x k * (Bbar *ᵥ x) j = x j * (Bbar *ᵥ x) k := hprop k j
      simp only [M, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      dsimp only [r]
      apply mul_left_cancel₀ hk
      rw [mul_zero]
      have hdiv : x k * (-((Bbar *ᵥ x) k / x k) * x j) = -((Bbar *ᵥ x) k * x j) := by
        field_simp [hk]
      rw [mul_add, hdiv]
      linear_combination hkj
    have hMdet : M.det = 0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨x, hx, hMx⟩
    have hMtr : (adjugate M).trace = 0 := by
      have hid := symm_adjugate_trace_identity M hMS x hMx k
      rw [hxx, mul_zero] at hid
      exact (mul_eq_zero.1 hid).resolve_left (pow_ne_zero 2 hk)
    refine ⟨r, ?_, ?_⟩
    · simpa [P] using (hPeval r).trans hMdet
    · simpa [P] using (hPderiv r).trans hMtr
  · rintro ⟨r, hr, hdr⟩ hMT
    let M : Matrix (Fin 3) (Fin 3) L := Bbar + r • (1 : Matrix (Fin 3) (Fin 3) L)
    have hMS : M.IsSymm := by
      change (Bbar + r • 1)ᵀ = Bbar + r • 1
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hSbar.eq]
    have hMdet : M.det = 0 := (hPeval r).symm.trans hr
    have hMtr : (adjugate M).trace = 0 := (hPderiv r).symm.trans hdr
    have hcontra : ∀ x : Fin 3 → L, x ≠ 0 → M *ᵥ x = 0 → dotProduct x x = 0 → False := by
      intro x hx hMx hxx
      have hBx : Bbar *ᵥ x = (-r) • x := by
        ext j
        have hj := congrFun hMx j
        simp only [M, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
        linear_combination hj
      have hxBx : dotProduct x (Bbar *ᵥ x) = 0 := by
        rw [hBx, dotProduct_smul, smul_eq_mul, hxx, mul_zero]
      obtain ⟨i, j, hij⟩ := hMT x hx hxx hxBx
      apply hij
      rw [hBx]; simp; ring
    by_cases hdiag : ∃ k : Fin 3, adjugate M k k ≠ 0
    · rcases hdiag with ⟨k, hk⟩
      let x : Fin 3 → L := fun i => adjugate M i k
      have hx : x ≠ 0 := fun h0 => hk (congrFun h0 k)
      have hMx : M *ᵥ x = 0 := by
        ext i
        have hmul := congrFun (congrFun (Matrix.mul_adjugate M) i) k
        rw [hMdet, zero_smul] at hmul
        simpa [x, Matrix.mulVec, dotProduct, Matrix.mul_apply] using hmul
      have hxx : dotProduct x x = 0 := by
        have hid := symm_adjugate_trace_identity M hMS x hMx k
        rw [hMtr, mul_zero] at hid
        exact (mul_eq_zero.1 hid.symm).resolve_left hk
      exact hcontra x hx hMx hxx
    push Not at hdiag
    have hadj0 : adjugate M = 0 := by
      ext i j
      have hsq := symm_adjugate_sq_eq_mul M hMS hMdet i j
      rw [hdiag i, zero_mul] at hsq
      exact sq_eq_zero_iff.1 hsq
    by_cases hM0 : M = 0
    · have hdeg2 : (X ^ 2 + 1 : Polynomial L).degree = 2 := by compute_degree!
      obtain ⟨ι, hι⟩ := IsAlgClosed.exists_root (X ^ 2 + 1 : Polynomial L) (by rw [hdeg2]; decide)
      have hι' : ι ^ 2 + 1 = 0 := by
        simpa [Polynomial.IsRoot.def] using hι
      let x : Fin 3 → L := ![1, ι, 0]
      have hx : x ≠ 0 := by intro h0; exact one_ne_zero (congrFun h0 0)
      have hxx : dotProduct x x = 0 := by
        simp [x, dotProduct, Fin.sum_univ_three]
        linear_combination hι'
      exact hcontra x hx (by simp [hM0]) hxx
    · have ⟨i0, j0, hij0⟩ : ∃ i0 j0 : Fin 3, M i0 j0 ≠ 0 := by
        by_contra hall; push Not at hall; apply hM0; ext i j; exact hall i j
      have hminor : ∀ k l : Fin 3, M i0 j0 * M k l = M k j0 * M i0 l := fun k l =>
        minor2_eq_zero_of_adjugate_eq_zero M hadj0 i0 j0 k l
      have hrow_ker : ∀ w : Fin 3 → L, dotProduct (M i0) w = 0 → M *ᵥ w = 0 := by
        intro w hw
        ext k
        simp only [Pi.zero_apply]
        apply mul_left_cancel₀ hij0
        rw [mul_zero]
        calc M i0 j0 * (M *ᵥ w) k
            = ∑ l : Fin 3, (M i0 j0 * M k l) * w l := by
                simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
          _ = ∑ l : Fin 3, (M k j0 * M i0 l) * w l := by
                refine Finset.sum_congr rfl fun l _ => by rw [hminor k l]
          _ = M k j0 * dotProduct (M i0) w := by
                rw [dotProduct, Finset.mul_sum]
                refine Finset.sum_congr rfl fun l _ => by ring
          _ = 0 := by rw [hw, mul_zero]
      have huv : ∃ u v : Fin 3 → L,
          dotProduct (M i0) u = 0 ∧ dotProduct (M i0) v = 0 ∧
          (∀ a b : L, a • u + b • v = 0 → a = 0 ∧ b = 0) := by
        have hfin3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
        rcases hfin3 j0 with rfl | rfl | rfl
        · refine ⟨![-M i0 1, M i0 0, 0], ![-M i0 2, 0, M i0 0], ?_, ?_, ?_⟩
          · simp [dotProduct, Fin.sum_univ_three]; ring
          · simp [dotProduct, Fin.sum_univ_three]; ring
          · intro a b hab
            have h1 := congrFun hab 1
            have h2 := congrFun hab 2
            simp at h1 h2
            exact ⟨h1.resolve_right hij0, h2.resolve_right hij0⟩
        · refine ⟨![M i0 1, -M i0 0, 0], ![0, -M i0 2, M i0 1], ?_, ?_, ?_⟩
          · simp [dotProduct, Fin.sum_univ_three]; ring
          · simp [dotProduct, Fin.sum_univ_three]; ring
          · intro a b hab
            have h0 := congrFun hab 0
            have h2 := congrFun hab 2
            simp at h0 h2
            exact ⟨h0.resolve_right hij0, h2.resolve_right hij0⟩
        · refine ⟨![M i0 2, 0, -M i0 0], ![0, M i0 2, -M i0 1], ?_, ?_, ?_⟩
          · simp [dotProduct, Fin.sum_univ_three]; ring
          · simp [dotProduct, Fin.sum_univ_three]; ring
          · intro a b hab
            have h0 := congrFun hab 0
            have h1 := congrFun hab 1
            simp at h0 h1
            exact ⟨h0.resolve_right hij0, h1.resolve_right hij0⟩
      rcases huv with ⟨u, v, hu, hv, hli⟩
      obtain ⟨x, hx, hxx, a, b, rfl⟩ := exists_isotropic_in_span2 u v hli
      have hMx : M *ᵥ (a • u + b • v) = 0 := by
        apply hrow_ker
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hu, hv, smul_zero, smul_zero,
          add_zero]
      exact hcontra (a • u + b • v) hx hMx hxx

end TransversalityAndDiscriminant

/-! ## Section 4: Counting Poncelet cubic triples -/

section PonceletTriples

variable {K : Type*} [Field K]

lemma cubicDisc_of_poncelet {t1 t2 t3 : K} (hchar : 3 < ringChar K)
    (ht3 : t3 ≠ 0) (hponc : 4 * t3 * t1 = t2 ^ 2) :
    2 * cubicDisc t1 t2 t3 = t2 ^ 3 - 54 * t3 ^ 2 := by
  have h8 : (8 : K) * t3 ^ 2 ≠ 0 := by
    have h2 := two_ne_zero hchar
    have : (8 : K) = 2 * 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h2) (pow_ne_zero 2 ht3)
  apply mul_left_cancel₀ h8
  unfold cubicDisc
  have h0 : 4 * t3 * t1 - t2 ^ 2 = 0 := sub_eq_zero.2 hponc
  have hdiff : (8 * t3 ^ 2) * (2 * (t1 ^ 2 * t2 ^ 2 - 4 * t2 ^ 3 - 4 * t1 ^ 3 * t3 - 27 * t3 ^ 2 +
      18 * t1 * t2 * t3) - (t2 ^ 3 - 54 * t3 ^ 2)) = 0 := by
    linear_combination ((4 * t3 * t1 + t2 ^ 2) * t2 ^ 2 - (16 * t3 ^ 2 * t1 ^ 2 +
      4 * t3 * t1 * t2 ^ 2 + t2 ^ 4) + 72 * t3 ^ 2 * t2) * h0
  linear_combination hdiff

variable [Fintype K]

lemma card_poncelet_triples [DecidableEq K] (hchar : 3 < ringChar K) :
    (Finset.univ.filter fun t : K × K × K =>
      t.2.2 ≠ 0 ∧ 4 * t.2.2 * t.1 = t.2.1 ^ 2 ∧ cubicDisc t.1 t.2.1 t.2.2 ≠ 0).card =
      (Fintype.card K - 1) ^ 2 := by
  set q := Fintype.card K
  have h2 := two_ne_zero hchar
  have h3 := three_ne_zero hchar
  have h4 := four_ne_zero hchar
  have h6 := six_ne_zero hchar
  have h54 := fiftyfour_ne_zero hchar
  have hq : 5 ≤ q := card_ge_five hchar
  let All := (Finset.univ : Finset K) ×ˢ (Finset.univ.erase (0 : K))
  let Good := All.filter fun p : K × K => p.1 ^ 3 ≠ 54 * p.2 ^ 2
  let Bad := All.filter fun p : K × K => p.1 ^ 3 = 54 * p.2 ^ 2
  have hbij1 : (Finset.univ.filter fun t : K × K × K =>
      t.2.2 ≠ 0 ∧ 4 * t.2.2 * t.1 = t.2.1 ^ 2 ∧ cubicDisc t.1 t.2.1 t.2.2 ≠ 0).card = Good.card := by
    refine Finset.card_bij (fun t _ => (t.2.1, t.2.2)) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      simp only [Good, All, Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
        Finset.mem_univ, true_and, and_true]
      refine ⟨ht.1, ?_⟩
      intro heq
      apply ht.2.2
      have hcd := cubicDisc_of_poncelet hchar ht.1 ht.2.1
      rw [heq, sub_self] at hcd
      exact (mul_eq_zero.1 hcd).resolve_left h2
    · intro t1 ht1 t2 ht2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
      simp only [Prod.mk.injEq] at heq
      rcases t1 with ⟨a1, b1, c1⟩; rcases t2 with ⟨a2, b2, c2⟩
      simp only at ht1 ht2 heq
      rcases heq with ⟨rfl, rfl⟩
      have ha : a1 = a2 := by
        apply mul_left_cancel₀ (mul_ne_zero h4 ht1.1)
        rw [ht1.2.1, ht2.2.1]
      rw [ha]
    · intro p hp
      simp only [Good, All, Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
        Finset.mem_univ, true_and, and_true] at hp
      refine ⟨(p.1 ^ 2 / (4 * p.2), p.1, p.2), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hponc : 4 * p.2 * (p.1 ^ 2 / (4 * p.2)) = p.1 ^ 2 := by
        field_simp [h4, hp.1]
      refine ⟨hp.1, hponc, ?_⟩
      intro h0
      apply hp.2
      have hcd := cubicDisc_of_poncelet hchar hp.1 hponc
      rw [h0, mul_zero] at hcd
      exact sub_eq_zero.1 hcd.symm
  have hBad : Bad.card = q - 1 := by
    have hbij2 : Bad.card = (Finset.univ.erase (0 : K)).card := by
      symm
      refine Finset.card_bij (fun s _ => (6 * s ^ 2, 2 * s ^ 3)) ?_ ?_ ?_
      · intro s hs
        have hs0 : s ≠ 0 := (Finset.mem_erase.1 hs).1
        simp only [Bad, All, Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
          Finset.mem_univ, true_and, and_true]
        refine ⟨mul_ne_zero h2 (pow_ne_zero 3 hs0), by ring⟩
      · intro s1 hs1 s2 hs2 heq
        have hs10 : s1 ≠ 0 := (Finset.mem_erase.1 hs1).1
        simp only [Prod.mk.injEq] at heq
        have hsq : s1 ^ 2 = s2 ^ 2 := by
          apply mul_left_cancel₀ h6; exact heq.1
        have hcu : s1 ^ 3 = s2 ^ 3 := by
          apply mul_left_cancel₀ h2; exact heq.2
        have : s1 * s1 ^ 2 = s2 * s1 ^ 2 := by
          calc s1 * s1 ^ 2 = s1 ^ 3 := by ring
            _ = s2 ^ 3 := hcu
            _ = s2 * s2 ^ 2 := by ring
            _ = s2 * s1 ^ 2 := by rw [hsq]
        exact mul_right_cancel₀ (pow_ne_zero 2 hs10) this
      · intro p hp
        simp only [Bad, All, Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
          Finset.mem_univ, true_and, and_true] at hp
        have hp1 : p.1 ≠ 0 := by
          intro h0
          rw [h0, zero_pow (by decide)] at hp
          exact mul_ne_zero h54 (pow_ne_zero 2 hp.1) hp.2.symm
        let s := 3 * p.2 / p.1
        have hs0 : s ≠ 0 := div_ne_zero (mul_ne_zero h3 hp.1) hp1
        refine ⟨s, Finset.mem_erase.2 ⟨hs0, Finset.mem_univ _⟩, ?_⟩
        ext
        · change 6 * s ^ 2 = p.1
          simp only [s]; field_simp [hp1]
          linear_combination -hp.2
        · change 2 * s ^ 3 = p.2
          simp only [s]; field_simp [hp1]
          linear_combination -p.2 * hp.2
    rw [hbij2, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hAll : All.card = q * (q - 1) := by
    rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hpart : Good.card + Bad.card = All.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext p; simp only [Good, Bad, Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Good, Bad, Finset.mem_filter] at h1 h2; exact h1.2 h2.2
  rw [hbij1]
  have hG : Good.card = q * (q - 1) - (q - 1) := by omega
  rw [hG]
  have hq1 : 1 ≤ q := by omega
  have hle : q - 1 ≤ q * (q - 1) := Nat.le_mul_of_pos_left _ (by omega)
  zify [hle, hq1]
  ring

end PonceletTriples

/-! ## Section 5: Fiber count for symmetric 3x3 matrices with a given separable charpoly -/

section FiberCount

variable {K : Type*} [Field K]

private def compMat (t1 t2 t3 : K) : ConicMatrix K :=
  ![![0, 0, -t3], ![1, 0, -t2], ![0, 1, -t1]]

private def interMat (t1 t2 : K) : ConicMatrix K :=
  ![![0, 0, 1], ![0, 1, -t1], ![1, -t1, t1 ^ 2 - t2]]

private def interMatInv (t1 t2 : K) : ConicMatrix K :=
  ![![t2, t1, 1], ![t1, 1, 0], ![1, 0, 0]]

private lemma compMat_charpoly (t1 t2 t3 : K) :
    (compMat t1 t2 t3).charpoly = cubicPoly t1 t2 t3 := by
  have h1 : (compMat t1 t2 t3).charpoly = PencilDet 1 (-(compMat t1 t2 t3)) := by
    rw [pencilDet_one_eq_neg_charpoly, neg_neg]
  rw [h1, pencilDet_one_eq]
  have hdet : (-(compMat t1 t2 t3)).det = t3 := by
    rw [Matrix.det_fin_three]; simp only [Matrix.neg_apply]; simp [compMat]
  rw [hdet]
  congr 1 <;> (simp only [Matrix.neg_apply]; simp [compMat]; try ring)

private lemma interMat_isSymm (t1 t2 : K) : (interMat t1 t2).IsSymm := by
  change (interMat t1 t2)ᵀ = interMat t1 t2
  ext i j
  rw [Matrix.transpose_apply]
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
    simp [interMat]

private lemma interMat_mul_inv (t1 t2 : K) : interMat t1 t2 * interMatInv t1 t2 = 1 := by
  ext i j; match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
    rw [mat_mul_apply3]; simp [interMat, interMatInv]; try ring

private lemma interMatInv_mul (t1 t2 : K) : interMatInv t1 t2 * interMat t1 t2 = 1 := by
  ext i j; match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
    rw [mat_mul_apply3]; simp [interMat, interMatInv]; try ring

private lemma interMat_det (t1 t2 : K) : (interMat t1 t2).det = -1 := by
  rw [Matrix.det_fin_three]; simp [interMat]

private lemma interMatInv_det (t1 t2 : K) : (interMatInv t1 t2).det = -1 := by
  rw [Matrix.det_fin_three]; simp [interMatInv]

private lemma interMat_intertwine (t1 t2 t3 : K) :
    interMat t1 t2 * compMat t1 t2 t3 = (compMat t1 t2 t3)ᵀ * interMat t1 t2 := by
  ext i j
  rw [mat_mul_apply3, mat_mul_apply3]
  simp only [Matrix.transpose_apply]
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
    simp [interMat, compMat]; try ring

private lemma interMatInv_intertwine (t1 t2 t3 : K) :
    interMatInv t1 t2 * (compMat t1 t2 t3)ᵀ = compMat t1 t2 t3 * interMatInv t1 t2 := by
  calc interMatInv t1 t2 * (compMat t1 t2 t3)ᵀ
      = interMatInv t1 t2 * (compMat t1 t2 t3)ᵀ * (interMat t1 t2 * interMatInv t1 t2) := by
          rw [interMat_mul_inv, Matrix.mul_one]
    _ = interMatInv t1 t2 * ((compMat t1 t2 t3)ᵀ * interMat t1 t2) * interMatInv t1 t2 := by
          simp [Matrix.mul_assoc]
    _ = interMatInv t1 t2 * (interMat t1 t2 * compMat t1 t2 t3) * interMatInv t1 t2 := by
          rw [interMat_intertwine]
    _ = (interMatInv t1 t2 * interMat t1 t2) * compMat t1 t2 t3 * interMatInv t1 t2 := by
          simp [Matrix.mul_assoc]
    _ = compMat t1 t2 t3 * interMatInv t1 t2 := by rw [interMatInv_mul, Matrix.one_mul]

private lemma isSymm_interMat_mul_of_comm {t1 t2 t3 : K} {U : ConicMatrix K}
    (hU : U * compMat t1 t2 t3 = compMat t1 t2 t3 * U) :
    (interMat t1 t2 * U).IsSymm := by
  have heq : ∀ i j : Fin 3, (U * compMat t1 t2 t3) i j = (compMat t1 t2 t3 * U) i j :=
    fun i j => congrFun (congrFun hU i) j
  have e00 := heq 0 0; rw [mat_mul_apply3, mat_mul_apply3] at e00; simp [compMat] at e00
  have e10 := heq 1 0; rw [mat_mul_apply3, mat_mul_apply3] at e10; simp [compMat] at e10
  have e20 := heq 2 0; rw [mat_mul_apply3, mat_mul_apply3] at e20; simp [compMat] at e20
  have e11 := heq 1 1; rw [mat_mul_apply3, mat_mul_apply3] at e11; simp [compMat] at e11
  have e21 := heq 2 1; rw [mat_mul_apply3, mat_mul_apply3] at e21; simp [compMat] at e21
  change (interMat t1 t2 * U)ᵀ = interMat t1 t2 * U
  ext i j
  rw [Matrix.transpose_apply, mat_mul_apply3, mat_mul_apply3]
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 => rfl
  | 0, 1 => simp [interMat]; linear_combination -e20
  | 1, 0 => simp [interMat]; linear_combination e20
  | 0, 2 => simp [interMat]; linear_combination -e21 - e10 + t1 * e20
  | 2, 0 => simp [interMat]; linear_combination e21 + e10 - t1 * e20
  | 1, 2 => simp [interMat]; linear_combination -e11 + t1 * e21
  | 2, 1 => simp [interMat]; linear_combination e11 - t1 * e21

private lemma no_double_root_of_cubicDisc_ne_zero {t1 t2 t3 : K}
    (hdisc : cubicDisc t1 t2 t3 ≠ 0) (r : K) :
    ¬ ((cubicPoly t1 t2 t3).eval r = 0 ∧ (cubicPoly t1 t2 t3).derivative.eval r = 0) := by
  rintro ⟨hr, hdr⟩
  apply hdisc
  rw [cubicDisc_eq_zero_iff_exists_double_root]
  let φ := algebraMap K (AlgebraicClosure K)
  refine ⟨φ r, ?_, ?_⟩
  · have : (cubicPoly (φ t1) (φ t2) (φ t3)).eval (φ r) = φ ((cubicPoly t1 t2 t3).eval r) := by
      simp [cubicPoly]
    rw [this, hr, map_zero]
  · have hder1 : (cubicPoly t1 t2 t3).derivative = C 3 * X ^ 2 + C (2 * t1) * X + C t2 := by
      simp [cubicPoly, Polynomial.derivative_add, Polynomial.derivative_mul,
        Polynomial.derivative_pow, Polynomial.derivative_C, Polynomial.derivative_X]
      ring
    have hder2 : (cubicPoly (φ t1) (φ t2) (φ t3)).derivative =
        C 3 * X ^ 2 + C (2 * φ t1) * X + C (φ t2) := by
      simp [cubicPoly, Polynomial.derivative_add, Polynomial.derivative_mul,
        Polynomial.derivative_pow, Polynomial.derivative_C, Polynomial.derivative_X]
      ring
    have : (cubicPoly (φ t1) (φ t2) (φ t3)).derivative.eval (φ r) =
        φ ((cubicPoly t1 t2 t3).derivative.eval r) := by
      rw [hder1, hder2]
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
        Polynomial.eval_X, map_add, map_mul, map_pow, map_ofNat]
    rw [this, hdr, map_zero]

private lemma exists_root_of_natDegree_eq_one {p : Polynomial K} (h : p.natDegree = 1) :
    ∃ r : K, p.eval r = 0 := by
  have hp : p = C (p.coeff 1) * X + C (p.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq h)
  have h1 : p.coeff 1 ≠ 0 := by
    have hp0 : p ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
    have := Polynomial.leadingCoeff_ne_zero.2 hp0
    simpa [Polynomial.leadingCoeff, h] using this
  refine ⟨-(p.coeff 0 / p.coeff 1), ?_⟩
  have hev := congrArg (Polynomial.eval (-(p.coeff 0 / p.coeff 1))) hp
  rw [hev]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  field_simp [h1]; ring

private lemma aeval_mulVec_of_eigenvector {M : ConicMatrix K} {r : K} {v : Fin 3 → K}
    (hv : M *ᵥ v = r • v) (f : Polynomial K) :
    (Polynomial.aeval M f) *ᵥ v = (f.eval r) • v := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Matrix.add_mulVec, hp, hq, Polynomial.eval_add, add_smul]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec]
    have hpow : ∀ m : ℕ, (M ^ m) *ᵥ v = (r ^ m) • v := by
      intro m
      induction m with
      | zero => simp
      | succ m hm =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, hm, Matrix.mulVec_smul, hv, smul_smul, pow_succ,
          mul_comm]
    rw [hpow n, smul_smul]

private lemma det_sub_eq_eval_charpoly (M : ConicMatrix K) (r : K) :
    (r • (1 : ConicMatrix K) - M).det = M.charpoly.eval r := by
  have h1 : M.charpoly = PencilDet 1 (-M) := by
    rw [pencilDet_one_eq_neg_charpoly, neg_neg]
  rw [h1, pencilDet_one_eq]
  simp only [cubicPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Matrix.det_fin_three, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.neg_apply, smul_eq_mul, ↓reduceIte,
    Fin.isValue, Fin.reduceEq, mul_one, mul_zero]
  ring

private lemma exists_cyclic_vector_three_roots {M : ConicMatrix K} {t1 t2 t3 r1 r2 r3 : K}
    (hchar : M.charpoly = cubicPoly t1 t2 t3)
    (hD_split : cubicPoly t1 t2 t3 = (X - C r1) * (X - C r2) * (X - C r3))
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h23 : r2 ≠ r3) :
    ∃ v : Fin 3 → K,
      ∀ f : Polynomial K, f.natDegree ≤ 2 → (Polynomial.aeval M f) *ᵥ v = 0 → f = 0 := by
  have mkEig : ∀ r : K, (cubicPoly t1 t2 t3).eval r = 0 → ∃ v : Fin 3 → K, v ≠ 0 ∧ M *ᵥ v = r • v := by
    intro r hr
    have hdet0 : (r • (1 : ConicMatrix K) - M).det = 0 := by
      rw [det_sub_eq_eval_charpoly, hchar]; exact hr
    obtain ⟨v, hv, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
    refine ⟨v, hv, ?_⟩
    ext i
    have hi := congrFun hmul i
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    linear_combination -hi
  obtain ⟨v1, hv1, hMv1⟩ := mkEig r1 (by rw [hD_split]; simp)
  obtain ⟨v2, hv2, hMv2⟩ := mkEig r2 (by rw [hD_split]; simp)
  obtain ⟨v3, hv3, hMv3⟩ := mkEig r3 (by rw [hD_split]; simp)
  refine ⟨v1 + v2 + v3, ?_⟩
  intro f hfdeg hfv
  have hsum : (f.eval r1) • v1 + (f.eval r2) • v2 + (f.eval r3) • v3 = 0 := by
    simpa [Matrix.mulVec_add, aeval_mulVec_of_eigenvector hMv1,
      aeval_mulVec_of_eigenvector hMv2, aeval_mulVec_of_eigenvector hMv3] using hfv
  have hfr1 : f.eval r1 = 0 := by
    let g : Polynomial K := (X - C r2) * (X - C r3)
    have h0 := congrArg ((Polynomial.aeval M g).mulVec) hsum
    rw [Matrix.mulVec_zero, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
      aeval_mulVec_of_eigenvector hMv1, aeval_mulVec_of_eigenvector hMv2,
      aeval_mulVec_of_eigenvector hMv3] at h0
    simp only [g, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_mul, mul_zero, zero_smul, smul_zero, add_zero,
      smul_smul] at h0
    have hsc := (smul_eq_zero.1 h0).resolve_right hv1
    exact (mul_eq_zero.1 hsc).resolve_right (mul_ne_zero (sub_ne_zero.2 h12) (sub_ne_zero.2 h13))
  have hfr2 : f.eval r2 = 0 := by
    let g : Polynomial K := (X - C r1) * (X - C r3)
    have h0 := congrArg ((Polynomial.aeval M g).mulVec) hsum
    rw [Matrix.mulVec_zero, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
      aeval_mulVec_of_eigenvector hMv1, aeval_mulVec_of_eigenvector hMv2,
      aeval_mulVec_of_eigenvector hMv3] at h0
    simp only [g, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_mul, mul_zero, zero_smul, smul_zero, add_zero,
      zero_add, smul_smul] at h0
    have hsc := (smul_eq_zero.1 h0).resolve_right hv2
    exact (mul_eq_zero.1 hsc).resolve_right
      (mul_ne_zero (sub_ne_zero.2 h12.symm) (sub_ne_zero.2 h23))
  have hfr3 : f.eval r3 = 0 := by
    let g : Polynomial K := (X - C r1) * (X - C r2)
    have h0 := congrArg ((Polynomial.aeval M g).mulVec) hsum
    rw [Matrix.mulVec_zero, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
      aeval_mulVec_of_eigenvector hMv1, aeval_mulVec_of_eigenvector hMv2,
      aeval_mulVec_of_eigenvector hMv3] at h0
    simp only [g, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_mul, mul_zero, zero_smul, smul_zero, add_zero,
      zero_add, smul_smul] at h0
    have hsc := (smul_eq_zero.1 h0).resolve_right hv3
    exact (mul_eq_zero.1 hsc).resolve_right
      (mul_ne_zero (sub_ne_zero.2 h13.symm) (sub_ne_zero.2 h23.symm))
  by_contra hf0
  obtain ⟨f1, hf1⟩ := Polynomial.dvd_iff_isRoot.2 hfr1
  have hf1_ne : f1 ≠ 0 := by intro h0; rw [h0, mul_zero] at hf1; exact hf0 hf1
  have hf1r2 : f1.eval r2 = 0 := by
    have := congrArg (Polynomial.eval r2) hf1
    rw [hfr2, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (sub_ne_zero.2 h12.symm)
  obtain ⟨f2, hf2⟩ := Polynomial.dvd_iff_isRoot.2 hf1r2
  have hf2_ne : f2 ≠ 0 := by intro h0; rw [h0, mul_zero] at hf2; exact hf1_ne hf2
  have hf2r3 : f2.eval r3 = 0 := by
    have := congrArg (Polynomial.eval r3) (hf1.trans (by rw [hf2]))
    rw [hfr3, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C] at this
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left
      (sub_ne_zero.2 h13.symm))).resolve_left (sub_ne_zero.2 h23.symm)
  obtain ⟨f3, hf3⟩ := Polynomial.dvd_iff_isRoot.2 hf2r3
  have hf3_ne : f3 ≠ 0 := by intro h0; rw [h0, mul_zero] at hf3; exact hf2_ne hf3
  have hdeg_ge : 3 ≤ f.natDegree := by
    have hfac : f = (X - C r1) * ((X - C r2) * ((X - C r3) * f3)) := by
      rw [hf1, hf2, hf3]
    rw [hfac,
      Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r1)
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero r2)
          (mul_ne_zero (Polynomial.X_sub_C_ne_zero r3) hf3_ne)),
      Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r2)
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero r3) hf3_ne),
      Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r3) hf3_ne,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
    omega
  omega

private lemma exists_cyclic_vector_one_root {M : ConicMatrix K} {t1 t2 t3 r1 : K} {Q : Polynomial K}
    (hchar : M.charpoly = cubicPoly t1 t2 t3) (hdisc : cubicDisc t1 t2 t3 ≠ 0)
    (hr1 : (cubicPoly t1 t2 t3).eval r1 = 0)
    (hDQ : cubicPoly t1 t2 t3 = (X - C r1) * Q)
    (hQ_ne : Q ≠ 0) (hQ_deg : Q.natDegree = 2) (hQr1 : Q.eval r1 ≠ 0)
    (hrootQ : ∀ r : K, Q.eval r ≠ 0) :
    ∃ v : Fin 3 → K,
      ∀ f : Polynomial K, f.natDegree ≤ 2 → (Polynomial.aeval M f) *ᵥ v = 0 → f = 0 := by
  classical
  have hCH : Polynomial.aeval M (cubicPoly t1 t2 t3) = 0 := by
    rw [← hchar]; exact Matrix.aeval_self_charpoly M
  have heig1 : ∃ v1 : Fin 3 → K, v1 ≠ 0 ∧ M *ᵥ v1 = r1 • v1 := by
    have hdet0 : (r1 • (1 : ConicMatrix K) - M).det = 0 := by
      rw [det_sub_eq_eval_charpoly, hchar]; exact hr1
    obtain ⟨v1, hv1, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
    refine ⟨v1, hv1, ?_⟩
    ext i
    have hi := congrFun hmul i
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    linear_combination -hi
  rcases heig1 with ⟨v1, hv1, hMv1⟩
  have hM_ne : M - r1 • (1 : ConicMatrix K) ≠ 0 := by
    intro h0
    have hMeq : M = r1 • (1 : ConicMatrix K) := sub_eq_zero.1 h0
    have hDcube : cubicPoly t1 t2 t3 = (X - C r1) ^ 3 := by
      rw [← hchar, hMeq]
      have h1 : (r1 • (1 : ConicMatrix K)).charpoly =
          PencilDet 1 (-(r1 • (1 : ConicMatrix K))) := by
        rw [pencilDet_one_eq_neg_charpoly, neg_neg]
      rw [h1, pencilDet_one_eq]
      simp only [cubicPoly, Matrix.det_fin_three, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.one_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq, smul_eq_mul, mul_one,
        mul_zero, map_add, map_sub, map_mul, map_neg, map_zero]
      ring
    apply no_double_root_of_cubicDisc_ne_zero hdisc r1
    refine ⟨hr1, ?_⟩
    rw [hDcube]
    simp [Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C]
  have hv2_ex : ∃ v2 : Fin 3 → K, v2 ≠ 0 ∧ (Polynomial.aeval M Q) *ᵥ v2 = 0 := by
    have ⟨i0, j0, hij0⟩ : ∃ i0 j0 : Fin 3, (M - r1 • (1 : ConicMatrix K)) i0 j0 ≠ 0 := by
      by_contra hall; push Not at hall; apply hM_ne; ext i j; exact hall i j
    let w : Fin 3 → K := Pi.single j0 1
    let v2 : Fin 3 → K := (M - r1 • (1 : ConicMatrix K)) *ᵥ w
    have hv2 : v2 ≠ 0 := by
      intro h0
      apply hij0
      have := congrFun h0 i0
      simpa [v2, w, Matrix.mulVec, dotProduct] using this
    refine ⟨v2, hv2, ?_⟩
    have hae : Polynomial.aeval M (X - C r1) = M - r1 • (1 : ConicMatrix K) := by
      simp [Algebra.algebraMap_eq_smul_one]
    have hQmul : Polynomial.aeval M Q * (M - r1 • (1 : ConicMatrix K)) = 0 := by
      rw [← hae, ← map_mul, mul_comm, ← hDQ, hCH]
    rw [show v2 = (M - r1 • (1 : ConicMatrix K)) *ᵥ w from rfl, Matrix.mulVec_mulVec,
      hQmul, Matrix.zero_mulVec]
  rcases hv2_ex with ⟨v2, hv2, hQv2⟩
  refine ⟨v1 + v2, ?_⟩
  intro f hfdeg hfv
  have hfr1 : f.eval r1 = 0 := by
    have h0 := congrArg ((Polynomial.aeval M Q).mulVec) hfv
    have h1 : (Polynomial.aeval M Q) *ᵥ ((Polynomial.aeval M f) *ᵥ v1) =
        (f.eval r1 * Q.eval r1) • v1 := by
      rw [aeval_mulVec_of_eigenvector hMv1 f, Matrix.mulVec_smul,
        aeval_mulVec_of_eigenvector hMv1 Q, smul_smul]
    have h2 : (Polynomial.aeval M Q) *ᵥ ((Polynomial.aeval M f) *ᵥ v2) = 0 := by
      rw [Matrix.mulVec_mulVec, ← map_mul, mul_comm Q f, map_mul, ← Matrix.mulVec_mulVec,
        hQv2, Matrix.mulVec_zero]
    rw [Matrix.mulVec_zero, Matrix.mulVec_add, Matrix.mulVec_add, h1, h2, add_zero] at h0
    have hsc := (smul_eq_zero.1 h0).resolve_right hv1
    exact (mul_eq_zero.1 hsc).resolve_right hQr1
  have hfv2 : (Polynomial.aeval M f) *ᵥ v2 = 0 := by
    rw [Matrix.mulVec_add, aeval_mulVec_of_eigenvector hMv1, hfr1, zero_smul, zero_add] at hfv
    exact hfv
  by_contra hf0
  obtain ⟨f1, hf1⟩ := Polynomial.dvd_iff_isRoot.2 hfr1
  have hf1_ne : f1 ≠ 0 := by intro h0; rw [h0, mul_zero] at hf1; exact hf0 hf1
  have hf1_deg : f1.natDegree ≤ 1 := by
    have h1 := congrArg Polynomial.natDegree hf1
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r1) hf1_ne,
      Polynomial.natDegree_X_sub_C] at h1
    omega
  let g := EuclideanDomain.gcd f Q
  have hg_dvd_f : g ∣ f := EuclideanDomain.gcd_dvd_left f Q
  have hg_dvd_Q : g ∣ Q := EuclideanDomain.gcd_dvd_right f Q
  have hg_ne : g ≠ 0 := fun h0 => hQ_ne (zero_dvd_iff.1 (h0 ▸ hg_dvd_Q))
  have hg_deg_le : g.natDegree ≤ 2 := by
    rw [← hQ_deg]; exact Polynomial.natDegree_le_of_dvd hg_dvd_Q hQ_ne
  have hg_deg_ne1 : g.natDegree ≠ 1 := by
    intro h1
    obtain ⟨r, hr⟩ := exists_root_of_natDegree_eq_one h1
    rcases hg_dvd_Q with ⟨k, hk⟩
    apply hrootQ r
    rw [hk, Polynomial.eval_mul, hr, zero_mul]
  have hQ_dvd_f : Q ∣ f := by
    by_cases hg0 : g.natDegree = 0
    · exfalso
      have hg_eq : g = C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hg0
      have hc0 : g.coeff 0 ≠ 0 := fun h0 => hg_ne (by rw [hg_eq, h0, map_zero])
      have hbez := EuclideanDomain.gcd_eq_gcd_ab f Q
      let aP : Polynomial K := C (g.coeff 0)⁻¹ * EuclideanDomain.gcdA f Q
      let bP : Polynomial K := C (g.coeff 0)⁻¹ * EuclideanDomain.gcdB f Q
      have h1 : (1 : Polynomial K) = aP * f + bP * Q := by
        have hmul : C (g.coeff 0)⁻¹ * g = 1 := by
          calc C (g.coeff 0)⁻¹ * g = C (g.coeff 0)⁻¹ * C (g.coeff 0) := congrArg _ hg_eq
            _ = C ((g.coeff 0)⁻¹ * g.coeff 0) := (map_mul _ _ _).symm
            _ = 1 := by rw [inv_mul_cancel₀ hc0, map_one]
        calc (1 : Polynomial K) = C (g.coeff 0)⁻¹ * g := hmul.symm
          _ = C (g.coeff 0)⁻¹ * (f * EuclideanDomain.gcdA f Q + Q * EuclideanDomain.gcdB f Q) := by
                rw [show g = EuclideanDomain.gcd f Q from rfl, hbez]
          _ = aP * f + bP * Q := by simp only [aP, bP]; ring
      have hv2_zero : v2 = 0 := by
        have h := congrArg (fun p : Polynomial K => (Polynomial.aeval M p) *ᵥ v2) h1
        rw [map_one, Matrix.one_mulVec, map_add, Matrix.add_mulVec,
          map_mul (Polynomial.aeval M) aP f, map_mul (Polynomial.aeval M) bP Q,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hfv2, hQv2,
          Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero] at h
        exact h
      exact hv2 hv2_zero
    · have hg2 : g.natDegree = 2 := by omega
      rcases hg_dvd_Q with ⟨k, hk⟩
      have hk_ne : k ≠ 0 := fun h0 => hQ_ne (by rw [hk, h0, mul_zero])
      have hk0 : k.natDegree = 0 := by
        have h1 := congrArg Polynomial.natDegree hk
        rw [hQ_deg, Polynomial.natDegree_mul hg_ne hk_ne, hg2] at h1
        omega
      have hk_eq : k = C (k.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hk0
      have hkc0 : k.coeff 0 ≠ 0 := fun h0 => hk_ne (by rw [hk_eq, h0, map_zero])
      have hQ_dvd_g : Q ∣ g := by
        refine ⟨C (k.coeff 0)⁻¹, ?_⟩
        calc g = g * 1 := (mul_one g).symm
          _ = g * C (k.coeff 0 * (k.coeff 0)⁻¹) := by rw [mul_inv_cancel₀ hkc0, map_one]
          _ = g * (C (k.coeff 0) * C (k.coeff 0)⁻¹) := by rw [map_mul]
          _ = g * (k * C (k.coeff 0)⁻¹) := by rw [← hk_eq]
          _ = (g * k) * C (k.coeff 0)⁻¹ := (mul_assoc _ _ _).symm
          _ = Q * C (k.coeff 0)⁻¹ := by rw [← hk]
      exact dvd_trans hQ_dvd_g hg_dvd_f
  have hQ_dvd_f1 : Q ∣ f1 := by
    let g2 := EuclideanDomain.gcd (X - C r1) Q
    have hg2_dvd_lin : g2 ∣ X - C r1 := EuclideanDomain.gcd_dvd_left _ _
    have hg2_dvd_Q : g2 ∣ Q := EuclideanDomain.gcd_dvd_right _ _
    have hg2_ne : g2 ≠ 0 := fun h0 => hQ_ne (zero_dvd_iff.1 (h0 ▸ hg2_dvd_Q))
    have hg2_deg_le : g2.natDegree ≤ 1 := by
      simpa [Polynomial.natDegree_X_sub_C] using
        Polynomial.natDegree_le_of_dvd hg2_dvd_lin (Polynomial.X_sub_C_ne_zero r1)
    have hg2_deg0 : g2.natDegree = 0 := by
      by_contra hne
      have h1 : g2.natDegree = 1 := by omega
      obtain ⟨r, hr⟩ := exists_root_of_natDegree_eq_one h1
      rcases hg2_dvd_Q with ⟨k, hk⟩
      exact hrootQ r (by rw [hk, Polynomial.eval_mul, hr, zero_mul])
    have hg2_eq : g2 = C (g2.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hg2_deg0
    have hc0 : g2.coeff 0 ≠ 0 := fun h0 => hg2_ne (by rw [hg2_eq, h0, map_zero])
    have hbez := EuclideanDomain.gcd_eq_gcd_ab (X - C r1) Q
    have h1 : (1 : Polynomial K) =
        (X - C r1) * (C (g2.coeff 0)⁻¹ * EuclideanDomain.gcdA (X - C r1) Q) +
        Q * (C (g2.coeff 0)⁻¹ * EuclideanDomain.gcdB (X - C r1) Q) := by
      have hmul : C (g2.coeff 0)⁻¹ * g2 = 1 := by
        calc C (g2.coeff 0)⁻¹ * g2 = C (g2.coeff 0)⁻¹ * C (g2.coeff 0) := congrArg _ hg2_eq
          _ = C ((g2.coeff 0)⁻¹ * g2.coeff 0) := (map_mul _ _ _).symm
          _ = 1 := by rw [inv_mul_cancel₀ hc0, map_one]
      calc (1 : Polynomial K) = C (g2.coeff 0)⁻¹ * g2 := hmul.symm
        _ = _ := by rw [show g2 = EuclideanDomain.gcd (X - C r1) Q from rfl, hbez]; ring
    rcases hQ_dvd_f with ⟨u, hu⟩
    refine ⟨u * (C (g2.coeff 0)⁻¹ * EuclideanDomain.gcdA (X - C r1) Q) +
      f1 * (C (g2.coeff 0)⁻¹ * EuclideanDomain.gcdB (X - C r1) Q), ?_⟩
    calc f1 = f1 * 1 := (mul_one f1).symm
      _ = f1 * ((X - C r1) * (C (g2.coeff 0)⁻¹ * EuclideanDomain.gcdA (X - C r1) Q) +
          Q * (C (g2.coeff 0)⁻¹ * EuclideanDomain.gcdB (X - C r1) Q)) := by rw [h1]
      _ = ((X - C r1) * f1) * (C (g2.coeff 0)⁻¹ * EuclideanDomain.gcdA (X - C r1) Q) +
          Q * (f1 * (C (g2.coeff 0)⁻¹ * EuclideanDomain.gcdB (X - C r1) Q)) := by ring
      _ = Q * u * (C (g2.coeff 0)⁻¹ * EuclideanDomain.gcdA (X - C r1) Q) +
          Q * (f1 * (C (g2.coeff 0)⁻¹ * EuclideanDomain.gcdB (X - C r1) Q)) := by rw [← hf1, hu]
      _ = _ := by ring
  have hle : Q.natDegree ≤ f1.natDegree := Polynomial.natDegree_le_of_dvd hQ_dvd_f1 hf1_ne
  omega

private lemma exists_cyclic_vector_no_root {M : ConicMatrix K} {t1 t2 t3 : K}
    (hchar : M.charpoly = cubicPoly t1 t2 t3)
    (hD_deg : (cubicPoly t1 t2 t3).natDegree = 3) (hD_ne : cubicPoly t1 t2 t3 ≠ 0)
    (hrootD : ∀ r : K, (cubicPoly t1 t2 t3).eval r ≠ 0) :
    ∃ v : Fin 3 → K,
      ∀ f : Polynomial K, f.natDegree ≤ 2 → (Polynomial.aeval M f) *ᵥ v = 0 → f = 0 := by
  classical
  let D : Polynomial K := cubicPoly t1 t2 t3
  have hCH : Polynomial.aeval M D = 0 := by
    change Polynomial.aeval M (cubicPoly t1 t2 t3) = 0
    rw [← hchar]; exact Matrix.aeval_self_charpoly M
  let v : Fin 3 → K := ![1, 0, 0]
  have hv : v ≠ 0 := by intro h0; exact one_ne_zero (congrFun h0 0)
  refine ⟨v, ?_⟩
  intro f hfdeg hfv
  by_contra hf0
  let g := EuclideanDomain.gcd f D
  have hg_dvd_f : g ∣ f := EuclideanDomain.gcd_dvd_left f D
  have hg_dvd_D : g ∣ D := EuclideanDomain.gcd_dvd_right f D
  have hg_ne : g ≠ 0 := fun h0 => hD_ne (zero_dvd_iff.1 (h0 ▸ hg_dvd_D))
  have hg_deg_le : g.natDegree ≤ 2 := le_trans (Polynomial.natDegree_le_of_dvd hg_dvd_f hf0) hfdeg
  have hg_ne1 : g.natDegree ≠ 1 := by
    intro h1
    obtain ⟨r, hr⟩ := exists_root_of_natDegree_eq_one h1
    rcases hg_dvd_D with ⟨k, hk⟩
    exact hrootD r (by rw [show cubicPoly t1 t2 t3 = D from rfl, hk, Polynomial.eval_mul, hr, zero_mul])
  have hg_ne2 : g.natDegree ≠ 2 := by
    intro h2
    rcases hg_dvd_D with ⟨k, hk⟩
    have hk_ne : k ≠ 0 := fun h0 => hD_ne (by rw [show cubicPoly t1 t2 t3 = D from rfl, hk, h0, mul_zero])
    have hk1 : k.natDegree = 1 := by
      have h1 := congrArg Polynomial.natDegree hk
      rw [show D.natDegree = 3 from hD_deg, Polynomial.natDegree_mul hg_ne hk_ne, h2] at h1
      omega
    obtain ⟨r, hr⟩ := exists_root_of_natDegree_eq_one hk1
    exact hrootD r (by rw [show cubicPoly t1 t2 t3 = D from rfl, hk, Polynomial.eval_mul, hr, mul_zero])
  have hg0 : g.natDegree = 0 := by omega
  have hg_eq : g = C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hg0
  have hc0 : g.coeff 0 ≠ 0 := fun h0 => hg_ne (by rw [hg_eq, h0, map_zero])
  have hbez := EuclideanDomain.gcd_eq_gcd_ab f D
  let aP : Polynomial K := C (g.coeff 0)⁻¹ * EuclideanDomain.gcdA f D
  let bP : Polynomial K := C (g.coeff 0)⁻¹ * EuclideanDomain.gcdB f D
  have h1 : (1 : Polynomial K) = aP * f + bP * D := by
    have hmul : C (g.coeff 0)⁻¹ * g = 1 := by
      calc C (g.coeff 0)⁻¹ * g = C (g.coeff 0)⁻¹ * C (g.coeff 0) := congrArg _ hg_eq
        _ = C ((g.coeff 0)⁻¹ * g.coeff 0) := (map_mul _ _ _).symm
        _ = 1 := by rw [inv_mul_cancel₀ hc0, map_one]
    calc (1 : Polynomial K) = C (g.coeff 0)⁻¹ * g := hmul.symm
      _ = C (g.coeff 0)⁻¹ * (f * EuclideanDomain.gcdA f D + D * EuclideanDomain.gcdB f D) := by
            rw [show g = EuclideanDomain.gcd f D from rfl, hbez]
      _ = aP * f + bP * D := by simp only [aP, bP]; ring
  have hv_zero : v = 0 := by
    have h := congrArg (fun p : Polynomial K => (Polynomial.aeval M p) *ᵥ v) h1
    rw [map_one, Matrix.one_mulVec, map_add, Matrix.add_mulVec,
      map_mul (Polynomial.aeval M) aP f, map_mul (Polynomial.aeval M) bP D,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hfv, hCH,
      Matrix.zero_mulVec, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero] at h
    exact h
  exact hv hv_zero

private lemma exists_cyclic_vector {M : ConicMatrix K} {t1 t2 t3 : K}
    (hchar : M.charpoly = cubicPoly t1 t2 t3) (hdisc : cubicDisc t1 t2 t3 ≠ 0) :
    ∃ v : Fin 3 → K,
      ∀ f : Polynomial K, f.natDegree ≤ 2 → (Polynomial.aeval M f) *ᵥ v = 0 → f = 0 := by
  let D : Polynomial K := cubicPoly t1 t2 t3
  have hD_deg : D.natDegree = 3 := by
    have hd : D.degree = 3 := by
      change (X ^ 3 + C t1 * X ^ 2 + C t2 * X + C t3).degree = 3; compute_degree!
    exact Polynomial.natDegree_eq_of_degree_eq_some hd
  have hD_monic : D.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hD_deg]; exact (cubicPoly_coeff t1 t2 t3).1
  have hD_ne : D ≠ 0 := hD_monic.ne_zero
  by_cases hrootD : ∃ r1 : K, D.eval r1 = 0
  · rcases hrootD with ⟨r1, hr1⟩
    obtain ⟨Q, hDQ⟩ := Polynomial.dvd_iff_isRoot.2 hr1
    have hQ_monic : Q.Monic := (Polynomial.monic_X_sub_C r1).of_mul_monic_left (hDQ ▸ hD_monic)
    have hQ_ne : Q ≠ 0 := hQ_monic.ne_zero
    have hQ_deg : Q.natDegree = 2 := by
      have h1 := congrArg Polynomial.natDegree hDQ
      rw [hD_deg, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r1) hQ_ne,
        Polynomial.natDegree_X_sub_C] at h1
      omega
    have hQr1 : Q.eval r1 ≠ 0 := by
      intro h0
      apply no_double_root_of_cubicDisc_ne_zero hdisc r1
      refine ⟨hr1, ?_⟩
      change D.derivative.eval r1 = 0
      rw [hDQ, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul]
      simp [h0]
    by_cases hrootQ : ∃ r2 : K, Q.eval r2 = 0
    · rcases hrootQ with ⟨r2, hr2⟩
      obtain ⟨L, hQL⟩ := Polynomial.dvd_iff_isRoot.2 hr2
      have hL_monic : L.Monic := (Polynomial.monic_X_sub_C r2).of_mul_monic_left (hQL ▸ hQ_monic)
      have hL_ne : L ≠ 0 := hL_monic.ne_zero
      have hL_deg : L.natDegree = 1 := by
        have h1 := congrArg Polynomial.natDegree hQL
        rw [hQ_deg, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r2) hL_ne,
          Polynomial.natDegree_X_sub_C] at h1
        omega
      let r3 : K := -L.coeff 0
      have hL_eq : L = X - C r3 := by
        have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hL_deg)
        have hlc : L.coeff 1 = 1 := by rw [← hL_deg]; exact hL_monic.leadingCoeff
        rw [hlc, map_one, one_mul] at hlin
        simp only [r3, map_neg, sub_neg_eq_add]; exact hlin
      have hD_split : cubicPoly t1 t2 t3 = (X - C r1) * (X - C r2) * (X - C r3) := by
        change D = _
        rw [hDQ, hQL, hL_eq, ← mul_assoc]
      have h12 : r1 ≠ r2 := by intro heq; subst heq; exact hQr1 hr2
      have h13 : r1 ≠ r3 := by intro heq; subst heq; apply hQr1; rw [hQL, hL_eq]; simp
      have h23 : r2 ≠ r3 := by
        intro heq; subst heq
        apply no_double_root_of_cubicDisc_ne_zero hdisc r3
        refine ⟨by rw [hD_split]; simp, ?_⟩
        rw [hD_split]
        simp [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
          Polynomial.derivative_C]
      exact exists_cyclic_vector_three_roots hchar hD_split h12 h13 h23
    · push Not at hrootQ
      exact exists_cyclic_vector_one_root hchar hdisc hr1 hDQ hQ_ne hQ_deg hQr1 hrootQ
  · push Not at hrootD
    exact exists_cyclic_vector_no_root hchar hD_deg hD_ne hrootD

private lemma exists_similar_compMat {M : ConicMatrix K} {t1 t2 t3 : K}
    (hchar : M.charpoly = cubicPoly t1 t2 t3) (hdisc : cubicDisc t1 t2 t3 ≠ 0) :
    ∃ P : GL (Fin 3) K, P.1 * compMat t1 t2 t3 * (P⁻¹ : GL (Fin 3) K).1 = M := by
  obtain ⟨v, hv⟩ := exists_cyclic_vector hchar hdisc
  let Pm : ConicMatrix K := fun i j =>
    match j with
    | 0 => v i
    | 1 => (M *ᵥ v) i
    | 2 => (M *ᵥ (M *ᵥ v)) i
  have hPdet : Pm.det ≠ 0 := by
    intro h0
    obtain ⟨c, hc0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    let f : Polynomial K := C (c 2) * X ^ 2 + C (c 1) * X + C (c 0)
    have hfdeg : f.natDegree ≤ 2 := by
      have h1 : (C (c 2) * X ^ 2 + C (c 1) * X).natDegree ≤ 2 :=
        le_trans (Polynomial.natDegree_add_le _ _) (max_le
          (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp))
          (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)))
      exact le_trans (Polynomial.natDegree_add_le _ _) (max_le h1 (by simp))
    have hfv : (Polynomial.aeval M f) *ᵥ v = 0 := by
      have hae : Polynomial.aeval M f =
          c 2 • (M * M) + c 1 • M + c 0 • (1 : ConicMatrix K) := by
        simp [f, Algebra.algebraMap_eq_smul_one, sq]
      rw [hae, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
      ext i
      have hi := congrFun hmul i
      simp only [Pm, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      linear_combination hi
    have hf0 : f = 0 := hv f hfdeg hfv
    apply hc0
    ext j
    have hc : ∀ k, f.coeff k = 0 := fun k => by rw [hf0, Polynomial.coeff_zero]
    match j with
    | 0 => simpa [f, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] using hc 0
    | 1 => simpa [f, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] using hc 1
    | 2 => simpa [f, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] using hc 2
  have hCH : M ^ 3 + t1 • M ^ 2 + t2 • M + t3 • (1 : ConicMatrix K) = 0 := by
    have h := Matrix.aeval_self_charpoly M
    rw [hchar] at h
    simpa [cubicPoly, Algebra.algebraMap_eq_smul_one] using h
  have hcomm : Pm * compMat t1 t2 t3 = M * Pm := by
    ext i j
    rw [mat_mul_apply3, mat_mul_apply3]
    match j with
    | 0 =>
      simp only [Pm, compMat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, mul_zero, mul_one, zero_add, add_zero]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    | 1 =>
      simp only [Pm, compMat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, mul_zero, mul_one, zero_add, add_zero]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    | 2 =>
      simp only [Pm, compMat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hM3 : (M *ᵥ (M *ᵥ (M *ᵥ v))) i =
          -(t1 * (M *ᵥ (M *ᵥ v)) i + t2 * (M *ᵥ v) i + t3 * v i) := by
        have h0 := congrFun (congrArg (· *ᵥ v) hCH) i
        rw [Matrix.zero_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
          Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h0
        have hp3 : (M ^ 3) *ᵥ v = M *ᵥ (M *ᵥ (M *ᵥ v)) := by
          rw [pow_succ', pow_succ', pow_one, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        have hp2 : (M ^ 2) *ᵥ v = M *ᵥ (M *ᵥ v) := by
          rw [sq, ← Matrix.mulVec_mulVec]
        rw [hp3, hp2] at h0
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
        linear_combination h0
      have hRHS : M i 0 * (M *ᵥ (M *ᵥ v)) 0 + M i 1 * (M *ᵥ (M *ᵥ v)) 1 +
          M i 2 * (M *ᵥ (M *ᵥ v)) 2 = (M *ᵥ (M *ᵥ (M *ᵥ v))) i := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hRHS, hM3]; ring
  let P : GL (Fin 3) K := mkGL3 Pm hPdet
  refine ⟨P, ?_⟩
  change Pm * compMat t1 t2 t3 * (P⁻¹ : GL (Fin 3) K).1 = M
  rw [hcomm, Matrix.mul_assoc]
  have hmul1 : Pm * (P⁻¹ : GL (Fin 3) K).1 = 1 := Units.mul_inv P
  rw [hmul1, Matrix.mul_one]

variable [Fintype K]

lemma card_symm_charpoly_eq [DecidableEq K] (hchar : 3 < ringChar K)
    (t1 t2 t3 : K) (hdisc : cubicDisc t1 t2 t3 ≠ 0) :
    (Finset.univ.filter fun M : ConicMatrix K =>
      M.IsSymm ∧ M.charpoly = cubicPoly t1 t2 t3).card =
      Fintype.card K * (Fintype.card K ^ 2 - 1) := by
  set q := Fintype.card K
  let C0 := compMat t1 t2 t3
  let S0 := interMat t1 t2
  let S0inv := interMatInv t1 t2
  let X := Finset.univ.filter fun P : GL (Fin 3) K => (P.1 * C0 * (P⁻¹ : GL (Fin 3) K).1).IsSymm
  let F := Finset.univ.filter fun M : ConicMatrix K => M.IsSymm ∧ M.charpoly = cubicPoly t1 t2 t3
  let G := Finset.univ.filter fun U : GL (Fin 3) K => U.1 * C0 = C0 * U.1
  let Gsq := G.filter fun U => IsSquare (- U.1.det)
  let Gnsq := G.filter fun U => ¬ IsSquare (- U.1.det)
  let O3 := Finset.univ.filter fun Q : GL (Fin 3) K => Q.1ᵀ * Q.1 = 1
  have hX_iff : ∀ P : GL (Fin 3) K,
      P ∈ X ↔ (P.1ᵀ * P.1) * C0 = C0ᵀ * (P.1ᵀ * P.1) := by
    intro P
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
    have hmul : P.1 * (P⁻¹ : GL (Fin 3) K).1 = 1 := Units.mul_inv P
    have hmulL : (P⁻¹ : GL (Fin 3) K).1 * P.1 = 1 := Units.inv_mul P
    have hmulT : (P⁻¹ : GL (Fin 3) K).1ᵀ * P.1ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hmul, Matrix.transpose_one]
    have hmulTL : P.1ᵀ * (P⁻¹ : GL (Fin 3) K).1ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hmulL, Matrix.transpose_one]
    constructor
    · intro hS
      have hEq : (P⁻¹ : GL (Fin 3) K).1ᵀ * C0ᵀ * P.1ᵀ = P.1 * C0 * (P⁻¹ : GL (Fin 3) K).1 := by
        simpa [Matrix.transpose_mul, Matrix.mul_assoc] using hS.eq
      calc (P.1ᵀ * P.1) * C0
          = P.1ᵀ * (P.1 * C0 * (P⁻¹ : GL (Fin 3) K).1) * P.1 := by
              simp [Matrix.mul_assoc]
        _ = P.1ᵀ * ((P⁻¹ : GL (Fin 3) K).1ᵀ * C0ᵀ * P.1ᵀ) * P.1 := by rw [← hEq]
        _ = (P.1ᵀ * (P⁻¹ : GL (Fin 3) K).1ᵀ) * C0ᵀ * (P.1ᵀ * P.1) := by simp [Matrix.mul_assoc]
        _ = C0ᵀ * (P.1ᵀ * P.1) := by rw [hmulTL, Matrix.one_mul]
    · intro hI
      change (P.1 * C0 * (P⁻¹ : GL (Fin 3) K).1)ᵀ = P.1 * C0 * (P⁻¹ : GL (Fin 3) K).1
      rw [Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.mul_assoc]
      calc (P⁻¹ : GL (Fin 3) K).1ᵀ * C0ᵀ * P.1ᵀ
          = (P⁻¹ : GL (Fin 3) K).1ᵀ * (C0ᵀ * (P.1ᵀ * P.1)) * (P⁻¹ : GL (Fin 3) K).1 := by
              simp [Matrix.mul_assoc]
        _ = (P⁻¹ : GL (Fin 3) K).1ᵀ * ((P.1ᵀ * P.1) * C0) * (P⁻¹ : GL (Fin 3) K).1 := by rw [← hI]
        _ = ((P⁻¹ : GL (Fin 3) K).1ᵀ * P.1ᵀ) * P.1 * C0 * (P⁻¹ : GL (Fin 3) K).1 := by
              simp [Matrix.mul_assoc]
        _ = P.1 * C0 * (P⁻¹ : GL (Fin 3) K).1 := by rw [hmulT, Matrix.one_mul]
  -- 1. |X| = |F| * |G|
  have hX_eq_FG : X.card = F.card * G.card := by
    have hmaps : ∀ P ∈ X, P.1 * C0 * (P⁻¹ : GL (Fin 3) K).1 ∈ F := by
      intro P hP
      simp only [X, F, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
      refine ⟨hP, ?_⟩
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Units.inv_mul P, Matrix.one_mul]
      exact compMat_charpoly t1 t2 t3
    have hfib : ∀ M ∈ F,
        (X.filter fun P => P.1 * C0 * (P⁻¹ : GL (Fin 3) K).1 = M).card = G.card := by
      intro M hM
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hM
      obtain ⟨P0, hP0⟩ := exists_similar_compMat hM.2 hdisc
      symm
      refine Finset.card_bij (fun U _ => P0 * U) ?_ ?_ ?_
      · intro U hU
        simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hU
        have hconj : (P0 * U).1 * C0 * ((P0 * U)⁻¹ : GL (Fin 3) K).1 = M := by
          have hinv : ((P0 * U)⁻¹ : GL (Fin 3) K).1 = (U⁻¹ : GL (Fin 3) K).1 * (P0⁻¹ : GL (Fin 3) K).1 := by
            simp [_root_.mul_inv_rev]
          rw [hinv]
          calc P0.1 * U.1 * C0 * ((U⁻¹ : GL (Fin 3) K).1 * (P0⁻¹ : GL (Fin 3) K).1)
              = P0.1 * (U.1 * C0) * (U⁻¹ : GL (Fin 3) K).1 * (P0⁻¹ : GL (Fin 3) K).1 := by
                  simp [Matrix.mul_assoc]
            _ = P0.1 * (C0 * U.1) * (U⁻¹ : GL (Fin 3) K).1 * (P0⁻¹ : GL (Fin 3) K).1 := by rw [hU]
            _ = P0.1 * C0 * (U.1 * (U⁻¹ : GL (Fin 3) K).1) * (P0⁻¹ : GL (Fin 3) K).1 := by
                  simp [Matrix.mul_assoc]
            _ = M := by rw [Units.mul_inv U, Matrix.mul_one, hP0]
        rw [Finset.mem_filter]
        refine ⟨?_, hconj⟩
        simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hconj]; exact hM.1
      · intro U1 _ U2 _ heq
        exact mul_left_cancel heq
      · intro P hP
        rw [Finset.mem_filter] at hP
        refine ⟨P0⁻¹ * P, ?_, by simp⟩
        simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 : P.1 * C0 * (P⁻¹ : GL (Fin 3) K).1 = P0.1 * C0 * (P0⁻¹ : GL (Fin 3) K).1 :=
          hP.2.trans hP0.symm
        calc (P0⁻¹ * P).1 * C0
            = (P0⁻¹ : GL (Fin 3) K).1 * (P.1 * C0 * (P⁻¹ : GL (Fin 3) K).1) * P.1 := by
                simp [Matrix.mul_assoc]
          _ = (P0⁻¹ : GL (Fin 3) K).1 * (P0.1 * C0 * (P0⁻¹ : GL (Fin 3) K).1) * P.1 := by rw [h1]
          _ = ((P0⁻¹ : GL (Fin 3) K).1 * P0.1) * C0 * (P0⁻¹ * P).1 := by simp [Matrix.mul_assoc]
          _ = C0 * (P0⁻¹ * P).1 := by rw [Units.inv_mul P0, Matrix.one_mul]
    have hsum := Finset.card_eq_sum_card_fiberwise hmaps
    rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  -- 2. 2 * |Gsq| = |G|
  have h2Gsq : 2 * Gsq.card = G.card := by
    obtain ⟨η, hη0, hη, hηinv⟩ := exists_nonsquare hchar
    let Em : ConicMatrix K := η • (1 : ConicMatrix K)
    have hEdet : Em.det = η ^ 3 := by simp [Em, Fintype.card_fin]
    have hEdet0 : Em.det ≠ 0 := by rw [hEdet]; exact pow_ne_zero 3 hη0
    let E : GL (Fin 3) K := mkGL3 Em hEdet0
    have hGsq_eq : Gsq.card = Gnsq.card := by
      refine Finset.card_bij (fun U _ => E * U) ?_ ?_ ?_
      · intro U hU
        rw [Finset.mem_filter] at hU ⊢
        rcases hU with ⟨hUG, hUsq⟩
        simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hUG ⊢
        have hdetU : -U.1.det ≠ 0 := neg_ne_zero.2 (Matrix.GeneralLinearGroup.det_ne_zero U)
        have hdetEU : -(E * U).1.det = η ^ 3 * (-U.1.det) := by
          change -(Em * U.1).det = _
          rw [Matrix.det_mul, hEdet]; ring
        refine ⟨?_, ?_⟩
        · change (Em * U.1) * C0 = C0 * (Em * U.1)
          simp [Em, hUG]
        · rw [hdetEU, isSquare_cube_mul_nonsquare hη0 hη hdetU]
          exact not_not.2 hUsq
      · intro U1 _ U2 _ heq
        exact mul_left_cancel heq
      · intro U hU
        rw [Finset.mem_filter] at hU
        rcases hU with ⟨hUG, hUnsq⟩
        refine ⟨E⁻¹ * U, ?_, by simp⟩
        rw [Finset.mem_filter]
        simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hUG ⊢
        have hEinv_val : (E⁻¹ : GL (Fin 3) K).1 = η⁻¹ • (1 : ConicMatrix K) := by
          have h1 : Em * (η⁻¹ • (1 : ConicMatrix K)) = 1 := by
            simp [Em, smul_smul, inv_mul_cancel₀ hη0]
          have h2 : (E⁻¹ : GL (Fin 3) K).1 * Em = 1 := Units.inv_mul E
          calc (E⁻¹ : GL (Fin 3) K).1 = (E⁻¹ : GL (Fin 3) K).1 * 1 := (Matrix.mul_one _).symm
            _ = (E⁻¹ : GL (Fin 3) K).1 * (Em * (η⁻¹ • (1 : ConicMatrix K))) := by rw [h1]
            _ = ((E⁻¹ : GL (Fin 3) K).1 * Em) * (η⁻¹ • (1 : ConicMatrix K)) := by rw [Matrix.mul_assoc]
            _ = η⁻¹ • (1 : ConicMatrix K) := by rw [h2, Matrix.one_mul]
        have hdetU : -U.1.det ≠ 0 := neg_ne_zero.2 (Matrix.GeneralLinearGroup.det_ne_zero U)
        have hdetEU : -(E⁻¹ * U).1.det = (η⁻¹) ^ 3 * (-U.1.det) := by
          change -((E⁻¹ : GL (Fin 3) K).1 * U.1).det = _
          rw [hEinv_val, Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
          ring
        refine ⟨?_, ?_⟩
        · change ((E⁻¹ : GL (Fin 3) K).1 * U.1) * C0 = C0 * ((E⁻¹ : GL (Fin 3) K).1 * U.1)
          rw [hEinv_val]; simp [hUG]
        · rw [hdetEU, isSquare_cube_mul_nonsquare (inv_ne_zero hη0) hηinv hdetU]
          exact hUnsq
    have hdisj : Disjoint Gsq Gnsq := by
      rw [Finset.disjoint_left]; intro U h1 h2
      rw [Finset.mem_filter] at h1 h2; exact h2.2 h1.2
    have hunion : Gsq ∪ Gnsq = G := by
      ext U; simp only [Gsq, Gnsq, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← hunion, Finset.card_union_of_disjoint hdisj, ← hGsq_eq, two_mul]
  -- 3. |X| = |Gsq| * |O3|
  let gmap : GL (Fin 3) K → GL (Fin 3) K := fun P =>
    mkGL3 (S0inv * (P.1ᵀ * P.1)) (by
      rw [Matrix.det_mul, interMatInv_det, Matrix.det_mul, Matrix.det_transpose]
      exact mul_ne_zero (neg_ne_zero.2 one_ne_zero)
        (mul_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero P)
          (Matrix.GeneralLinearGroup.det_ne_zero P)))
  have hX_eq_GsqO3 : X.card = Gsq.card * O3.card := by
    have hmaps : ∀ P ∈ X, gmap P ∈ Gsq := by
      intro P hP
      have hI := (hX_iff P).1 hP
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
        change (S0inv * (P.1ᵀ * P.1)) * C0 = C0 * (S0inv * (P.1ᵀ * P.1))
        calc S0inv * (P.1ᵀ * P.1) * C0
            = S0inv * ((P.1ᵀ * P.1) * C0) := by rw [Matrix.mul_assoc]
          _ = S0inv * (C0ᵀ * (P.1ᵀ * P.1)) := by rw [hI]
          _ = (S0inv * C0ᵀ) * (P.1ᵀ * P.1) := by rw [Matrix.mul_assoc]
          _ = (C0 * S0inv) * (P.1ᵀ * P.1) := by rw [interMatInv_intertwine]
          _ = C0 * (S0inv * (P.1ᵀ * P.1)) := by rw [Matrix.mul_assoc]
      · refine ⟨P.1.det, ?_⟩
        change -(S0inv * (P.1ᵀ * P.1)).det = P.1.det * P.1.det
        rw [Matrix.det_mul, interMatInv_det, Matrix.det_mul, Matrix.det_transpose]
        ring
    have hfib : ∀ U ∈ Gsq, (X.filter fun P => gmap P = U).card = O3.card := by
      intro U hU
      rw [Finset.mem_filter] at hU
      rcases hU with ⟨hUG, hUsq⟩
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hUG
      let S : ConicMatrix K := S0 * U.1
      have hSS : S.IsSymm := isSymm_interMat_mul_of_comm hUG
      have hSdet : S.det = -U.1.det := by
        rw [Matrix.det_mul, interMat_det]; ring
      have hSdet0 : S.det ≠ 0 := by
        rw [hSdet]; exact neg_ne_zero.2 (Matrix.GeneralLinearGroup.det_ne_zero U)
      obtain ⟨P0, hP0⟩ := (symm_congruent_one_iff_isSquare_det hchar S hSS hSdet0).2
        (hSdet ▸ hUsq)
      have hP0_mem : P0 ∈ X := by
        rw [hX_iff, hP0]
        calc S0 * U.1 * C0 = S0 * (U.1 * C0) := by rw [Matrix.mul_assoc]
          _ = S0 * (C0 * U.1) := by rw [hUG]
          _ = (S0 * C0) * U.1 := by rw [Matrix.mul_assoc]
          _ = (C0ᵀ * S0) * U.1 := by rw [interMat_intertwine]
          _ = C0ᵀ * (S0 * U.1) := by rw [Matrix.mul_assoc]
      have hgP0 : gmap P0 = U := by
        apply Units.ext
        change S0inv * (P0.1ᵀ * P0.1) = U.1
        rw [hP0, ← Matrix.mul_assoc, interMatInv_mul, Matrix.one_mul]
      symm
      refine Finset.card_bij (fun Q _ => Q * P0) ?_ ?_ ?_
      · intro Q hQ
        simp only [O3, Finset.mem_filter, Finset.mem_univ, true_and] at hQ
        have hQP : (Q * P0).1ᵀ * (Q * P0).1 = P0.1ᵀ * P0.1 := by
          calc (Q * P0).1ᵀ * (Q * P0).1
              = P0.1ᵀ * (Q.1ᵀ * Q.1) * P0.1 := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
            _ = P0.1ᵀ * P0.1 := by rw [hQ, Matrix.mul_one]
        rw [Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · rw [hX_iff, hQP]; exact (hX_iff P0).1 hP0_mem
        · apply Units.ext
          change S0inv * ((Q * P0).1ᵀ * (Q * P0).1) = U.1
          rw [hQP]; exact congrArg Units.val hgP0
      · intro Q1 _ Q2 _ heq
        exact mul_right_cancel heq
      · intro P hP
        rw [Finset.mem_filter] at hP
        refine ⟨P * P0⁻¹, ?_, by simp⟩
        simp only [O3, Finset.mem_filter, Finset.mem_univ, true_and]
        have hPP0 : P.1ᵀ * P.1 = P0.1ᵀ * P0.1 := by
          have h1 : S0inv * (P.1ᵀ * P.1) = S0inv * (P0.1ᵀ * P0.1) := by
            have h := congrArg Units.val (hP.2.trans hgP0.symm)
            exact h
          calc P.1ᵀ * P.1 = (S0 * S0inv) * (P.1ᵀ * P.1) := by rw [interMat_mul_inv, Matrix.one_mul]
            _ = S0 * (S0inv * (P.1ᵀ * P.1)) := by rw [Matrix.mul_assoc]
            _ = S0 * (S0inv * (P0.1ᵀ * P0.1)) := by rw [h1]
            _ = (S0 * S0inv) * (P0.1ᵀ * P0.1) := by rw [Matrix.mul_assoc]
            _ = P0.1ᵀ * P0.1 := by rw [interMat_mul_inv, Matrix.one_mul]
        have h2 : P0.1 * (P0⁻¹ : GL (Fin 3) K).1 = 1 := Units.mul_inv P0
        have h1 : (P0⁻¹ : GL (Fin 3) K).1ᵀ * P0.1ᵀ = 1 := by
          rw [← Matrix.transpose_mul, h2, Matrix.transpose_one]
        calc (P * P0⁻¹).1ᵀ * (P * P0⁻¹).1
            = (P0⁻¹ : GL (Fin 3) K).1ᵀ * (P.1ᵀ * P.1) * (P0⁻¹ : GL (Fin 3) K).1 := by
                simp [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = (P0⁻¹ : GL (Fin 3) K).1ᵀ * (P0.1ᵀ * P0.1) * (P0⁻¹ : GL (Fin 3) K).1 := by rw [hPP0]
          _ = ((P0⁻¹ : GL (Fin 3) K).1ᵀ * P0.1ᵀ) * (P0.1 * (P0⁻¹ : GL (Fin 3) K).1) := by
                simp [Matrix.mul_assoc]
          _ = 1 := by rw [h1, h2, Matrix.mul_one]
    have hsum := Finset.card_eq_sum_card_fiberwise hmaps
    rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  -- 4. Combine and cancel 2 * |G|
  have hGpos : 0 < G.card := by
    refine Finset.card_pos.2 ⟨1, ?_⟩
    simp [G]
  have heq : F.card * (2 * G.card) = (q * (q ^ 2 - 1)) * (2 * G.card) := by
    calc F.card * (2 * G.card)
        = 2 * (F.card * G.card) := by ring
      _ = 2 * X.card := by rw [hX_eq_FG]
      _ = (2 * Gsq.card) * O3.card := by rw [hX_eq_GsqO3]; ring
      _ = G.card * (2 * q * (q ^ 2 - 1)) := by rw [h2Gsq, card_O3 hchar]
      _ = (q * (q ^ 2 - 1)) * (2 * G.card) := by ring
  exact Nat.eq_of_mul_eq_mul_right (by omega) heq

end FiberCount

/-! ## Section 6: Final assembly -/

section MainTheorem

lemma main_proof (K : Type) [Field K] [Fintype K] (hchar : 3 < ringChar K) :
    let q := Fintype.card K
    (TrianglePairs K).ncard = (q ^ 5 - q ^ 2) * (q + 1) * q * (q - 1) ^ 2 := by
  classical
  set q := Fintype.card K
  have hq : 5 ≤ q := card_ge_five hchar
  let Unnorm := Finset.univ.filter fun p : ConicMatrix K × ConicMatrix K =>
    p.1.IsSymm ∧ p.2.IsSymm ∧ p.1.det ≠ 0 ∧ p.2.det ≠ 0 ∧
    MeetsTransversely p.1 p.2 ∧ TriangleCondition p.1 p.2
  let Norm := Unnorm.filter fun p => IsNormalized p.1 ∧ IsNormalized p.2
  have hncard : (TrianglePairs K).ncard = Norm.card := by
    have hset : TrianglePairs K = (Norm : Set (ConicMatrix K × ConicMatrix K)) := by
      ext p
      simp only [TrianglePairs, Set.mem_ofPred_eq, Finset.mem_coe, Norm, Unnorm, Finset.mem_filter,
        Finset.mem_univ, true_and]
      tauto
    rw [hset, Set.ncard_coe_finset]
  -- Step 1: Unnorm.card = Norm.card * (q - 1) ^ 2
  have hUnnorm_eq_Norm : Unnorm.card = Norm.card * (q - 1) ^ 2 := by
    have hbij : Unnorm.card = (Norm ×ˢ ((Finset.univ : Finset Kˣ) ×ˢ (Finset.univ : Finset Kˣ))).card := by
      symm
      refine Finset.card_bij
        (fun x _ => ((x.2.1 : K) • x.1.1, (x.2.2 : K) • x.1.2)) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_product, Finset.mem_univ, and_true] at hx
        simp only [Norm, Unnorm, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rcases hx with ⟨⟨h1S, h2S, h1d, h2d, hMT, hTC⟩, -, -⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · change ((x.2.1 : K) • x.1.1)ᵀ = (x.2.1 : K) • x.1.1
          rw [Matrix.transpose_smul, h1S.eq]
        · change ((x.2.2 : K) • x.1.2)ᵀ = (x.2.2 : K) • x.1.2
          rw [Matrix.transpose_smul, h2S.eq]
        · rw [Matrix.det_smul, Fintype.card_fin]
          exact mul_ne_zero (pow_ne_zero 3 x.2.1.ne_zero) h1d
        · rw [Matrix.det_smul, Fintype.card_fin]
          exact mul_ne_zero (pow_ne_zero 3 x.2.2.ne_zero) h2d
        · rw [meetsTransversely_smul_left x.2.1.ne_zero,
            meetsTransversely_smul_right x.2.2.ne_zero]
          exact hMT
        · rw [triangleCondition_smul_left x.2.1.ne_zero,
            triangleCondition_smul_right x.2.2.ne_zero]
          exact hTC
      · intro x1 hx1 x2 hx2 heq
        simp only [Finset.mem_product, Finset.mem_univ, and_true] at hx1 hx2
        simp only [Norm, Finset.mem_filter] at hx1 hx2
        simp only [Prod.mk.injEq] at heq
        have hA := smul_eq_smul_of_isNormalized hx1.2.1 hx2.2.1 x1.2.1.ne_zero x2.2.1.ne_zero heq.1
        have hB := smul_eq_smul_of_isNormalized hx1.2.2 hx2.2.2 x1.2.2.ne_zero x2.2.2.ne_zero heq.2
        exact Prod.ext (Prod.ext hA.2 hB.2) (Prod.ext (Units.ext hA.1) (Units.ext hB.1))
      · intro p hp
        simp only [Unnorm, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp with ⟨h1S, h2S, h1d, h2d, hMT, hTC⟩
        have hp1_ne : p.1 ≠ 0 := by intro h0; apply h1d; rw [h0, Matrix.det_zero]
        have hp2_ne : p.2 ≠ 0 := by intro h0; apply h2d; rw [h0, Matrix.det_zero]
        let c1 : K := firstNonzeroVal p.1
        let c2 : K := firstNonzeroVal p.2
        have hc1 : c1 ≠ 0 := firstNonzeroVal_ne_zero hp1_ne
        have hc2 : c2 ≠ 0 := firstNonzeroVal_ne_zero hp2_ne
        let A' : ConicMatrix K := c1⁻¹ • p.1
        let B' : ConicMatrix K := c2⁻¹ • p.2
        refine ⟨((A', B'), (Units.mk0 c1 hc1, Units.mk0 c2 hc2)), ?_, ?_⟩
        · simp only [Finset.mem_product, Finset.mem_univ, and_true]
          simp only [Norm, Unnorm, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
            isNormalized_inv_smul_firstNonzeroVal hp1_ne,
            isNormalized_inv_smul_firstNonzeroVal hp2_ne⟩
          · change (c1⁻¹ • p.1)ᵀ = c1⁻¹ • p.1; rw [Matrix.transpose_smul, h1S.eq]
          · change (c2⁻¹ • p.2)ᵀ = c2⁻¹ • p.2; rw [Matrix.transpose_smul, h2S.eq]
          · rw [Matrix.det_smul, Fintype.card_fin]
            exact mul_ne_zero (pow_ne_zero 3 (inv_ne_zero hc1)) h1d
          · rw [Matrix.det_smul, Fintype.card_fin]
            exact mul_ne_zero (pow_ne_zero 3 (inv_ne_zero hc2)) h2d
          · rw [meetsTransversely_smul_left (inv_ne_zero hc1),
              meetsTransversely_smul_right (inv_ne_zero hc2)]
            exact hMT
          · rw [triangleCondition_smul_left (inv_ne_zero hc1),
              triangleCondition_smul_right (inv_ne_zero hc2)]
            exact hTC
        · exact Prod.ext (by simp [A', smul_smul, mul_inv_cancel₀ hc1])
            (by simp [B', smul_smul, mul_inv_cancel₀ hc2])
    rw [hbij, Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_units, sq]
  -- Step 2: Unnorm.card = Sinv.card * (fiber 1).card
  let Sinv := Finset.univ.filter fun A : ConicMatrix K => A.IsSymm ∧ A.det ≠ 0
  let fiber : ConicMatrix K → Finset (ConicMatrix K) := fun A =>
    Finset.univ.filter fun B : ConicMatrix K =>
      B.IsSymm ∧ B.det ≠ 0 ∧ MeetsTransversely A B ∧ TriangleCondition A B
  have hfiber_const : ∀ A ∈ Sinv, (fiber A).card = (fiber 1).card := by
    intro A hA
    simp only [Sinv, Finset.mem_filter, Finset.mem_univ, true_and] at hA
    obtain ⟨c, P, hAP⟩ := symm_exists_scale_congruent_one hchar A hA.1 hA.2
    symm
    refine Finset.card_bij (fun B _ => P.1ᵀ * B * P.1) ?_ ?_ ?_
    · intro B hB
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
      refine ⟨isSymm_congruent hB.1, ?_, ?_, ?_⟩
      · rw [det_congruent]
        exact mul_ne_zero (mul_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero P)
          (Matrix.GeneralLinearGroup.det_ne_zero P)) hB.2.1
      · rw [hAP, meetsTransversely_smul_left c.ne_zero]
        have h1P : P.1ᵀ * (1 : ConicMatrix K) * P.1 = P.1ᵀ * P.1 := by simp
        rw [← h1P, meetsTransversely_congruent (by simp) P]
        exact hB.2.2.1
      · rw [hAP, triangleCondition_smul_left c.ne_zero]
        have h1P : P.1ᵀ * (1 : ConicMatrix K) * P.1 = P.1ᵀ * P.1 := by simp
        rw [← h1P, triangleCondition_congruent P]
        exact hB.2.2.2
    · intro B1 _ B2 _ heq
      have hmul : P.1 * (P⁻¹ : GL (Fin 3) K).1 = 1 := Units.mul_inv P
      have hmulT : (P⁻¹ : GL (Fin 3) K).1ᵀ * P.1ᵀ = 1 := by
        rw [← Matrix.transpose_mul, hmul, Matrix.transpose_one]
      have h := congrArg (fun M => (P⁻¹ : GL (Fin 3) K).1ᵀ * M * (P⁻¹ : GL (Fin 3) K).1) heq
      calc B1 = 1 * B1 * 1 := by simp
        _ = ((P⁻¹ : GL (Fin 3) K).1ᵀ * P.1ᵀ) * B1 * (P.1 * (P⁻¹ : GL (Fin 3) K).1) := by
              rw [hmulT, hmul]
        _ = (P⁻¹ : GL (Fin 3) K).1ᵀ * (P.1ᵀ * B1 * P.1) * (P⁻¹ : GL (Fin 3) K).1 := by
              simp [Matrix.mul_assoc]
        _ = (P⁻¹ : GL (Fin 3) K).1ᵀ * (P.1ᵀ * B2 * P.1) * (P⁻¹ : GL (Fin 3) K).1 := h
        _ = ((P⁻¹ : GL (Fin 3) K).1ᵀ * P.1ᵀ) * B2 * (P.1 * (P⁻¹ : GL (Fin 3) K).1) := by
              simp [Matrix.mul_assoc]
        _ = B2 := by rw [hmulT, hmul]; simp
    · intro B hB
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hB
      let B0 : ConicMatrix K := (P⁻¹ : GL (Fin 3) K).1ᵀ * B * (P⁻¹ : GL (Fin 3) K).1
      have hmul : (P⁻¹ : GL (Fin 3) K).1 * P.1 = 1 := Units.inv_mul P
      have hmulT : P.1ᵀ * (P⁻¹ : GL (Fin 3) K).1ᵀ = 1 := by
        rw [← Matrix.transpose_mul, hmul, Matrix.transpose_one]
      have hPB0 : P.1ᵀ * B0 * P.1 = B := by
        calc P.1ᵀ * B0 * P.1
            = (P.1ᵀ * (P⁻¹ : GL (Fin 3) K).1ᵀ) * B * ((P⁻¹ : GL (Fin 3) K).1 * P.1) := by
                simp [B0, Matrix.mul_assoc]
          _ = B := by rw [hmulT, hmul]; simp
      refine ⟨B0, ?_, hPB0⟩
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨isSymm_congruent hB.1, ?_, ?_, ?_⟩
      · rw [det_congruent]
        exact mul_ne_zero (mul_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero P⁻¹)
          (Matrix.GeneralLinearGroup.det_ne_zero P⁻¹)) hB.2.1
      · have hMT := hB.2.2.1
        rw [hAP, meetsTransversely_smul_left c.ne_zero, ← hPB0] at hMT
        have h1P : P.1ᵀ * (1 : ConicMatrix K) * P.1 = P.1ᵀ * P.1 := by simp
        rw [← h1P, meetsTransversely_congruent (by simp) P] at hMT
        exact hMT
      · have hTC := hB.2.2.2
        rw [hAP, triangleCondition_smul_left c.ne_zero, ← hPB0] at hTC
        have h1P : P.1ᵀ * (1 : ConicMatrix K) * P.1 = P.1ᵀ * P.1 := by simp
        rw [← h1P, triangleCondition_congruent P] at hTC
        exact hTC
  have hUnnorm_eq_prod : Unnorm.card = Sinv.card * (fiber 1).card := by
    have hmaps : ∀ p ∈ Unnorm, p.1 ∈ Sinv := by
      intro p hp
      simp only [Unnorm, Sinv, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1, hp.2.2.1⟩
    have hfib : ∀ A ∈ Sinv, (Unnorm.filter fun p => p.1 = A).card = (fiber 1).card := by
      intro A hA
      rw [← hfiber_const A hA]
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter] at hp
        simp only [Unnorm, fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rw [← hp.2]
        exact ⟨hp.1.2.1, hp.1.2.2.2.1, hp.1.2.2.2.2.1, hp.1.2.2.2.2.2⟩
      · intro p1 hp1 p2 hp2 heq
        rw [Finset.mem_filter] at hp1 hp2
        exact Prod.ext (hp1.2.trans hp2.2.symm) heq
      · intro B hB
        simp only [Sinv, fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
        refine ⟨(A, B), ?_, rfl⟩
        rw [Finset.mem_filter]
        simp only [Unnorm, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨hA.1, hB.1, hA.2, hB.2.1, hB.2.2.1, hB.2.2.2⟩, trivial⟩
    have hsum := Finset.card_eq_sum_card_fiberwise hmaps
    rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  -- Step 3: (fiber 1).card = (q - 1) ^ 2 * (q * (q ^ 2 - 1))
  let Triples := Finset.univ.filter fun t : K × K × K =>
    t.2.2 ≠ 0 ∧ 4 * t.2.2 * t.1 = t.2.1 ^ 2 ∧ cubicDisc t.1 t.2.1 t.2.2 ≠ 0
  let GoodM := Finset.univ.filter fun M : ConicMatrix K =>
    M.IsSymm ∧ M.charpoly.coeff 0 ≠ 0 ∧
    4 * M.charpoly.coeff 0 * M.charpoly.coeff 2 = M.charpoly.coeff 1 ^ 2 ∧
    cubicDisc (M.charpoly.coeff 2) (M.charpoly.coeff 1) (M.charpoly.coeff 0) ≠ 0
  have hfiber1_eq_GoodM : (fiber 1).card = GoodM.card := by
    refine Finset.card_bij (fun B _ => -B) ?_ ?_ ?_
    · intro B hB
      simp only [fiber, GoodM, Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
      have hcp : (-B).charpoly = PencilDet 1 B := (pencilDet_one_eq_neg_charpoly B).symm
      rw [hcp]
      refine ⟨?_, ?_, hB.2.2.2, (meetsTransversely_one_iff_cubicDisc_ne_zero B hB.1).1 hB.2.2.1⟩
      · change (-B)ᵀ = -B; rw [Matrix.transpose_neg, hB.1.eq]
      · rw [pencilDet_one_eq, (cubicPoly_coeff _ _ _).2.2.2]; exact hB.2.1
    · intro B1 _ B2 _ heq
      exact neg_inj.1 heq
    · intro M hM
      simp only [fiber, GoodM, Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
      refine ⟨-M, ?_, neg_neg M⟩
      have hcp : PencilDet 1 (-M) = M.charpoly := by
        rw [pencilDet_one_eq_neg_charpoly, neg_neg]
      have hMS : (-M).IsSymm := by change (-M)ᵀ = -M; rw [Matrix.transpose_neg, hM.1.eq]
      refine ⟨hMS, ?_, ?_, ?_⟩
      · have hc0 : (PencilDet 1 (-M)).coeff 0 = (-M).det := by
          rw [pencilDet_one_eq]; exact (cubicPoly_coeff _ _ _).2.2.2
        rw [← hc0, hcp]; exact hM.2.1
      · rw [meetsTransversely_one_iff_cubicDisc_ne_zero (-M) hMS, hcp]
        exact hM.2.2.2
      · change 4 * (PencilDet 1 (-M)).coeff 0 * (PencilDet 1 (-M)).coeff 2 =
          (PencilDet 1 (-M)).coeff 1 ^ 2
        rw [hcp]; exact hM.2.2.1
  have hGoodM_card : GoodM.card = (q - 1) ^ 2 * (q * (q ^ 2 - 1)) := by
    let proj : ConicMatrix K → K × K × K :=
      fun M => (M.charpoly.coeff 2, M.charpoly.coeff 1, M.charpoly.coeff 0)
    have hmaps : ∀ M ∈ GoodM, proj M ∈ Triples := by
      intro M hM
      simp only [GoodM, Triples, proj, Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
      exact ⟨hM.2.1, hM.2.2.1, hM.2.2.2⟩
    have hfib : ∀ t ∈ Triples, (GoodM.filter fun M => proj M = t).card = q * (q ^ 2 - 1) := by
      rintro ⟨t1, t2, t3⟩ ht
      simp only [Triples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have heq_set : (GoodM.filter fun M => proj M = (t1, t2, t3)) =
          Finset.univ.filter fun M : ConicMatrix K =>
            M.IsSymm ∧ M.charpoly = cubicPoly t1 t2 t3 := by
        ext M
        simp only [GoodM, proj, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hMS, -, -, -⟩, h2, h1, h0⟩
          refine ⟨hMS, ?_⟩
          rw [charpoly_eq_cubic M, h2, h1, h0]
        · rintro ⟨hMS, hcp⟩
          have hc2 : M.charpoly.coeff 2 = t1 := by rw [hcp]; exact (cubicPoly_coeff _ _ _).2.1
          have hc1 : M.charpoly.coeff 1 = t2 := by rw [hcp]; exact (cubicPoly_coeff _ _ _).2.2.1
          have hc0 : M.charpoly.coeff 0 = t3 := by rw [hcp]; exact (cubicPoly_coeff _ _ _).2.2.2
          refine ⟨⟨hMS, hc0 ▸ ht.1, hc0 ▸ hc1 ▸ hc2 ▸ ht.2.1, hc0 ▸ hc1 ▸ hc2 ▸ ht.2.2⟩,
            hc2, hc1, hc0⟩
      rw [heq_set]
      exact card_symm_charpoly_eq hchar t1 t2 t3 ht.2.2
    have hsum := Finset.card_eq_sum_card_fiberwise hmaps
    rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul,
      card_poncelet_triples hchar]
  -- Step 4: Cancel (q - 1) ^ 2
  rw [hncard]
  have hfinal : Norm.card * (q - 1) ^ 2 =
      ((q ^ 5 - q ^ 2) * (q + 1) * q * (q - 1) ^ 2) * (q - 1) ^ 2 := by
    rw [← hUnnorm_eq_Norm, hUnnorm_eq_prod, hfiber1_eq_GoodM, hGoodM_card]
    have hSinv_card : Sinv.card = (q - 1) * (q ^ 5 - q ^ 2) := card_symm_inv hchar
    rw [hSinv_card]
    have hq1 : 1 ≤ q := by omega
    have hq2 : 1 ≤ q ^ 2 := by nlinarith
    have hq25 : q ^ 2 ≤ q ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
    zify [hq1, hq2, hq25]
    ring
  have hpos : 0 < (q - 1) ^ 2 := by
    have : 1 ≤ q - 1 := by omega
    nlinarith
  exact Nat.eq_of_mul_eq_mul_right hpos hfinal

end MainTheorem

end Arxiv230916978

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_16978.main :=
  fun K _ _ hchar => Arxiv230916978.main_proof K hchar
