import OMAStatements.S_mo_233082
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

namespace OMA.P_mo_233082

open OMA.S_mo_233082
open scoped Matrix

private lemma star_eq_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    star M = Mᵀ := by
  ext i j
  simp

private lemma isUnit_of_mul_eq_one {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hAB : A * B = 1) (hBA : B * A = 1) : IsUnit A :=
  ⟨⟨A, B, hAB, hBA⟩, rfl⟩

private lemma mul_inv_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) :
    A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)

private lemma inv_mul_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) :
    A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)

private lemma isUnit_inv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) :
    IsUnit A⁻¹ :=
  isUnit_of_mul_eq_one (inv_mul_of_isUnit hA) (mul_inv_of_isUnit hA)

private lemma isUnit_transpose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) :
    IsUnit Aᵀ := by
  refine isUnit_of_mul_eq_one (B := A⁻¹ᵀ) ?_ ?_
  · rw [← Matrix.transpose_mul, inv_mul_of_isUnit hA, Matrix.transpose_one]
  · rw [← Matrix.transpose_mul, mul_inv_of_isUnit hA, Matrix.transpose_one]

private lemma transpose_inv_eq_inv_transpose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) : Aᵀ⁻¹ = A⁻¹ᵀ := by
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.transpose_mul, inv_mul_of_isUnit hA, Matrix.transpose_one]

private lemma posDef_transpose_mul_mul_same {n : ℕ} {A U : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hU : IsUnit U) : (Uᵀ * A * U).PosDef := by
  rw [← star_eq_transpose]
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hU).mpr hA

private lemma exists_symm_sqrt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    ∃ S Sinv : Matrix (Fin n) (Fin n) ℝ,
      Sᵀ = S ∧ Sinvᵀ = Sinv ∧ S * S = A ∧ S * Sinv = 1 ∧ Sinv * S = 1 := by
  let hH := hA.isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let lam : Fin n → ℝ := hH.eigenvalues
  have hlam : ∀ i, 0 < lam i := hA.eigenvalues_pos
  have hUUT : U * Uᵀ = 1 := by
    rw [← star_eq_transpose]
    exact Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hUTU : Uᵀ * U = 1 := by
    rw [← star_eq_transpose]
    exact Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal lam * Uᵀ := by
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [U, lam, star_eq_transpose, RCLike.ofReal_real_eq_id] using h
  let S : Matrix (Fin n) (Fin n) ℝ := U * Matrix.diagonal (fun i => Real.sqrt (lam i)) * Uᵀ
  let Sinv : Matrix (Fin n) (Fin n) ℝ := U * Matrix.diagonal (fun i => (Real.sqrt (lam i))⁻¹) * Uᵀ
  refine ⟨S, Sinv, ?_, ?_, ?_, ?_, ?_⟩
  · simp [S, Matrix.transpose_mul, mul_assoc]
  · simp [Sinv, Matrix.transpose_mul, mul_assoc]
  · calc S * S
        = U * Matrix.diagonal (fun i => Real.sqrt (lam i)) * (Uᵀ * U) *
            Matrix.diagonal (fun i => Real.sqrt (lam i)) * Uᵀ := by simp [S, mul_assoc]
      _ = U * (Matrix.diagonal (fun i => Real.sqrt (lam i)) *
            Matrix.diagonal (fun i => Real.sqrt (lam i))) * Uᵀ := by
          rw [hUTU, mul_one]; simp [mul_assoc]
      _ = U * Matrix.diagonal lam * Uᵀ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          congr 1; funext i
          exact Real.mul_self_sqrt (le_of_lt (hlam i))
      _ = A := hspec.symm
  · calc S * Sinv
        = U * Matrix.diagonal (fun i => Real.sqrt (lam i)) * (Uᵀ * U) *
            Matrix.diagonal (fun i => (Real.sqrt (lam i))⁻¹) * Uᵀ := by simp [S, Sinv, mul_assoc]
      _ = U * (Matrix.diagonal (fun i => Real.sqrt (lam i)) *
            Matrix.diagonal (fun i => (Real.sqrt (lam i))⁻¹)) * Uᵀ := by
          rw [hUTU, mul_one]; simp [mul_assoc]
      _ = U * 1 * Uᵀ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
          congr 1; funext i
          exact mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hlam i)))
      _ = 1 := by rw [mul_one, hUUT]
  · calc Sinv * S
        = U * Matrix.diagonal (fun i => (Real.sqrt (lam i))⁻¹) * (Uᵀ * U) *
            Matrix.diagonal (fun i => Real.sqrt (lam i)) * Uᵀ := by simp [S, Sinv, mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (Real.sqrt (lam i))⁻¹) *
            Matrix.diagonal (fun i => Real.sqrt (lam i))) * Uᵀ := by
          rw [hUTU, mul_one]; simp [mul_assoc]
      _ = U * 1 * Uᵀ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
          congr 1; funext i
          exact inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hlam i)))
      _ = 1 := by rw [mul_one, hUUT]

private lemma one_le_diag_mul_inv_diag {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ}
    (hY : Y.PosDef) (i : Fin n) : 1 ≤ Y i i * Y⁻¹ i i := by
  obtain ⟨R, Rinv, hRT, hRinvT, hRR, hR_Rinv, _⟩ := exists_symm_sqrt hY
  have hYinv : Y⁻¹ = Rinv * Rinv := by
    apply Matrix.inv_eq_right_inv
    calc Y * (Rinv * Rinv)
        = (R * R) * (Rinv * Rinv) := by rw [hRR]
      _ = R * (R * Rinv) * Rinv := by simp [mul_assoc]
      _ = 1 := by rw [hR_Rinv, mul_one, hR_Rinv]
  have hYii : Y i i = ∑ k : Fin n, (R k i) ^ 2 := by
    rw [← hRR, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsym : R i k = R k i := by
      have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M k i) hRT
      simpa [Matrix.transpose_apply] using this
    rw [hsym, sq]
  have hYinvii : Y⁻¹ i i = ∑ k : Fin n, (Rinv k i) ^ 2 := by
    rw [hYinv, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsym : Rinv i k = Rinv k i := by
      have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M k i) hRinvT
      simpa [Matrix.transpose_apply] using this
    rw [hsym, sq]
  have h1 : (1 : ℝ) = ∑ k : Fin n, R k i * Rinv k i := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) hR_Rinv
    simp only [Matrix.one_apply_eq, Matrix.mul_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsym : R i k = R k i := by
      have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M k i) hRT
      simpa [Matrix.transpose_apply] using this
    rw [hsym]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k : Fin n => R k i)
    (fun k : Fin n => Rinv k i)
  rw [← h1, ← hYii, ← hYinvii] at hcs
  simpa using hcs

private lemma best_pos {x : ℝ} (hx : 0 < x) : 0 < best x := by
  unfold best
  split_ifs
  · linarith [Real.sqrt_nonneg (1 - 4 * x)]
  · exact Real.sqrt_pos.mpr hx

private lemma best_residual {x : ℝ} (hx : 0 < x) :
    best x + (best x)⁻¹ * x - 1 = max 0 (2 * Real.sqrt x - 1) := by
  have hsq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt (le_of_lt hx)
  have hsqrt_nonneg : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  unfold best
  split_ifs with h
  · have hle : 2 * Real.sqrt x - 1 ≤ 0 := by nlinarith
    rw [max_eq_left hle]
    have h1 : 0 ≤ 1 - 4 * x := by linarith
    have hpos : 0 < (1 + Real.sqrt (1 - 4 * x)) / 2 := by
      linarith [Real.sqrt_nonneg (1 - 4 * x)]
    have hne : (1 + Real.sqrt (1 - 4 * x)) / 2 ≠ 0 := ne_of_gt hpos
    field_simp [hne]
    nlinarith [Real.sq_sqrt h1]
  · have hge : 0 ≤ 2 * Real.sqrt x - 1 := by nlinarith
    rw [max_eq_right hge]
    have hne : Real.sqrt x ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hx)
    field_simp [hne]
    nlinarith

private lemma sq_max_zero_le_sq {u v : ℝ} (h : v ≤ u) : (max 0 v) ^ 2 ≤ u ^ 2 := by
  by_cases hv : v ≤ 0
  · rw [max_eq_left hv]
    nlinarith
  · rw [max_eq_right (le_of_not_ge hv)]
    nlinarith

private lemma residual_change_of_vars {n : ℕ}
    {A C T X : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hT : IsUnit T) (hA : A = T * Tᵀ) (hC : Tᵀ * C * T = Matrix.diagonal d)
    (hX : X.PosDef) :
    let Y := Tᵀ * X * T
    T⁻¹ * (A * X + X⁻¹ * C - 1) * T = Y + Y⁻¹ * Matrix.diagonal d - 1 := by
  intro Y
  have hX_unit : IsUnit X := hX.isUnit
  have hT_mul : T * T⁻¹ = 1 := mul_inv_of_isUnit hT
  have hT_inv_mul : T⁻¹ * T = 1 := inv_mul_of_isUnit hT
  have hTT_mul : Tᵀ * Tᵀ⁻¹ = 1 := mul_inv_of_isUnit (isUnit_transpose hT)
  have hTT_inv_mul : Tᵀ⁻¹ * Tᵀ = 1 := inv_mul_of_isUnit (isUnit_transpose hT)
  have hX_mul : X * X⁻¹ = 1 := mul_inv_of_isUnit hX_unit
  have hYinv : Y⁻¹ = T⁻¹ * X⁻¹ * Tᵀ⁻¹ := by
    apply Matrix.inv_eq_right_inv
    calc Y * (T⁻¹ * X⁻¹ * Tᵀ⁻¹)
        = Tᵀ * X * (T * T⁻¹) * X⁻¹ * Tᵀ⁻¹ := by simp [Y, mul_assoc]
      _ = Tᵀ * (X * X⁻¹) * Tᵀ⁻¹ := by rw [hT_mul, mul_one]; simp [mul_assoc]
      _ = 1 := by rw [hX_mul, mul_one, hTT_mul]
  calc T⁻¹ * (A * X + X⁻¹ * C - 1) * T
      = T⁻¹ * (A * X) * T + T⁻¹ * (X⁻¹ * C) * T - T⁻¹ * 1 * T := by
        simp [mul_add, add_mul, mul_sub, sub_mul]
    _ = Y + Y⁻¹ * Matrix.diagonal d - 1 := by
        have h1 : T⁻¹ * (A * X) * T = Y := by
          rw [hA]
          calc T⁻¹ * (T * Tᵀ * X) * T
              = (T⁻¹ * T) * (Tᵀ * X * T) := by simp [mul_assoc]
            _ = Y := by rw [hT_inv_mul, one_mul]
        have h2 : T⁻¹ * (X⁻¹ * C) * T = Y⁻¹ * Matrix.diagonal d := by
          rw [hYinv, ← hC]
          calc T⁻¹ * (X⁻¹ * C) * T
              = T⁻¹ * X⁻¹ * 1 * C * T := by simp [mul_assoc]
            _ = T⁻¹ * X⁻¹ * (Tᵀ⁻¹ * Tᵀ) * C * T := by rw [hTT_inv_mul]
            _ = T⁻¹ * X⁻¹ * Tᵀ⁻¹ * (Tᵀ * C * T) := by simp [mul_assoc]
        have h3 : T⁻¹ * (1 : Matrix (Fin n) (Fin n) ℝ) * T = 1 := by
          rw [mul_one, hT_inv_mul]
        rw [h1, h2, h3]

lemma main_proof : ∀ (n : ℕ) (A C : Matrix (Fin n) (Fin n) ℝ),
    A.PosDef → C.PosDef →
    ∃ (T : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
      IsUnit T ∧ A = T * T.transpose ∧
      T.transpose * C * T = Matrix.diagonal d ∧ (∀ i, 0 < d i) ∧
      let B := T.transpose⁻¹ * Matrix.diagonal (best ∘ d) * T⁻¹
      B.PosDef ∧ loss A B C T = ∑ i, (max 0 (2 * Real.sqrt (d i) - 1)) ^ 2 ∧
      ∀ X : Matrix (Fin n) (Fin n) ℝ, X.PosDef → loss A B C T ≤ loss A X C T := by
  intro n A C hA hC
  obtain ⟨S, Sinv, hST, _, hSS, hS_Sinv, hSinv_S⟩ := exists_symm_sqrt hA
  have hS_unit : IsUnit S := isUnit_of_mul_eq_one hS_Sinv hSinv_S
  let M : Matrix (Fin n) (Fin n) ℝ := Sᵀ * C * S
  have hM : M.PosDef := posDef_transpose_mul_mul_same hC hS_unit
  let hMH := hM.isHermitian
  let Q : Matrix (Fin n) (Fin n) ℝ := (hMH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let d : Fin n → ℝ := hMH.eigenvalues
  have hd : ∀ i, 0 < d i := hM.eigenvalues_pos
  have hQQT : Q * Qᵀ = 1 := by
    rw [← star_eq_transpose]
    exact Unitary.coe_mul_star_self hMH.eigenvectorUnitary
  have hQTQ : Qᵀ * Q = 1 := by
    rw [← star_eq_transpose]
    exact Unitary.coe_star_mul_self hMH.eigenvectorUnitary
  have hQMQ : Qᵀ * M * Q = Matrix.diagonal d := by
    have h := hMH.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    simpa [Q, d, star_eq_transpose, RCLike.ofReal_real_eq_id] using h
  let T : Matrix (Fin n) (Fin n) ℝ := S * Q
  have hT_unit : IsUnit T := by
    refine isUnit_of_mul_eq_one (B := Qᵀ * Sinv) ?_ ?_
    · calc T * (Qᵀ * Sinv)
          = S * (Q * Qᵀ) * Sinv := by simp [T, mul_assoc]
        _ = 1 := by rw [hQQT, mul_one, hS_Sinv]
    · calc Qᵀ * Sinv * T
          = Qᵀ * (Sinv * S) * Q := by simp [T, mul_assoc]
        _ = 1 := by rw [hSinv_S, mul_one, hQTQ]
  have hAT : A = T * Tᵀ := by
    calc A = S * S := hSS.symm
      _ = S * (Q * Qᵀ) * Sᵀ := by rw [hQQT, mul_one, hST]
      _ = T * Tᵀ := by simp [T, Matrix.transpose_mul, mul_assoc]
  have hCT : Tᵀ * C * T = Matrix.diagonal d := by
    calc Tᵀ * C * T
        = Qᵀ * (Sᵀ * C * S) * Q := by simp [T, Matrix.transpose_mul, mul_assoc]
      _ = Matrix.diagonal d := hQMQ
  let B : Matrix (Fin n) (Fin n) ℝ := Tᵀ⁻¹ * Matrix.diagonal (best ∘ d) * T⁻¹
  have hD : (Matrix.diagonal (best ∘ d)).PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun i => best_pos (hd i)
  have hB : B.PosDef := by
    have hB_eq : B = (T⁻¹)ᵀ * Matrix.diagonal (best ∘ d) * T⁻¹ := by
      simp only [B, transpose_inv_eq_inv_transpose hT_unit]
    rw [hB_eq]
    exact posDef_transpose_mul_mul_same hD (isUnit_inv hT_unit)
  have hT_inv_mul : T⁻¹ * T = 1 := inv_mul_of_isUnit hT_unit
  have hTT_mul : Tᵀ * Tᵀ⁻¹ = 1 := mul_inv_of_isUnit (isUnit_transpose hT_unit)
  have hYB : Tᵀ * B * T = Matrix.diagonal (best ∘ d) := by
    calc Tᵀ * B * T
        = (Tᵀ * Tᵀ⁻¹) * Matrix.diagonal (best ∘ d) * (T⁻¹ * T) := by simp [B, mul_assoc]
      _ = Matrix.diagonal (best ∘ d) := by rw [hTT_mul, hT_inv_mul, one_mul, mul_one]
  have hYB_inv : (Tᵀ * B * T)⁻¹ = Matrix.diagonal (fun i => (best (d i))⁻¹) := by
    rw [hYB]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i
    exact mul_inv_cancel₀ (ne_of_gt (best_pos (hd i)))
  have hlossB : loss A B C T = ∑ i, (max 0 (2 * Real.sqrt (d i) - 1)) ^ 2 := by
    have hEB : T⁻¹ * (A * B + B⁻¹ * C - 1) * T =
        Matrix.diagonal (fun i => max 0 (2 * Real.sqrt (d i) - 1)) := by
      rw [residual_change_of_vars hT_unit hAT hCT hB, hYB_inv, hYB]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply, Matrix.one_apply, Function.comp_apply]
      split_ifs with hij
      · subst hij
        exact best_residual (hd i)
      · ring
    change ∑ i, ∑ j, ((T⁻¹ * (A * B + B⁻¹ * C - 1) * T) i j) ^ 2 =
        ∑ i, (max 0 (2 * Real.sqrt (d i) - 1)) ^ 2
    rw [hEB]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  refine ⟨T, d, hT_unit, hAT, hCT, hd, hB, hlossB, ?_⟩
  intro X hX
  rw [hlossB]
  let Y := Tᵀ * X * T
  have hY : Y.PosDef := posDef_transpose_mul_mul_same hX hT_unit
  have hEX : T⁻¹ * (A * X + X⁻¹ * C - 1) * T = Y + Y⁻¹ * Matrix.diagonal d - 1 :=
    residual_change_of_vars hT_unit hAT hCT hX
  change ∑ i, (max 0 (2 * Real.sqrt (d i) - 1)) ^ 2 ≤
      ∑ i, ∑ j, ((T⁻¹ * (A * X + X⁻¹ * C - 1) * T) i j) ^ 2
  rw [hEX]
  refine Finset.sum_le_sum fun i _ => ?_
  have hdiag_le : ((Y + Y⁻¹ * Matrix.diagonal d - 1) i i) ^ 2 ≤
      ∑ j, ((Y + Y⁻¹ * Matrix.diagonal d - 1) i j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  refine le_trans ?_ hdiag_le
  apply sq_max_zero_le_sq
  have hEntry : (Y + Y⁻¹ * Matrix.diagonal d - 1) i i = Y i i + Y⁻¹ i i * d i - 1 := by
    simp [Matrix.mul_diagonal]
  rw [hEntry]
  have hYii_pos : 0 < Y i i := hY.diag_pos
  have hcs : 1 ≤ Y i i * Y⁻¹ i i := one_le_diag_mul_inv_diag hY i
  have hsq : (Real.sqrt (d i)) ^ 2 = d i := Real.sq_sqrt (le_of_lt (hd i))
  have hmul_nonneg : 0 ≤ Y i i * (Y i i + Y⁻¹ i i * d i - 2 * Real.sqrt (d i)) := by
    nlinarith [sq_nonneg (Y i i - Real.sqrt (d i)), hd i]
  nlinarith

end OMA.P_mo_233082

theorem OMA.solution : type_of% @OMA.S_mo_233082.main :=
  OMA.P_mo_233082.main_proof
