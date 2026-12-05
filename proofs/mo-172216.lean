import OMAStatements.S_mo_172216

open Matrix

open OMA.S_mo_172216

lemma trace_cs {n : ℕ} (P T : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosDef) (hp : 0 < P⁻¹.trace) :
    T.trace ^ 2 ≤ P⁻¹.trace * (T * P * Tᵀ).trace := by
  have hPt : Pᵀ = P := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hP.isHermitian.eq
  have hUt : (P⁻¹)ᵀ = P⁻¹ := by rw [transpose_nonsing_inv, hPt]
  have hdet := (isUnit_iff_isUnit_det P).mp hP.isUnit
  let p := P⁻¹.trace
  let t := T.trace
  let V := p • T - t • P⁻¹
  have hV : 0 ≤ (V * P * Vᵀ).trace := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (hP.posSemidef.mul_mul_conjTranspose_same V).trace_nonneg
  have hcalc :
      (V * P * Vᵀ).trace =
        p * p * (T * P * Tᵀ).trace - p * t * t := by
    dsimp only [V]
    simp only [transpose_sub, transpose_smul, hUt, sub_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm, trace_sub, trace_smul, smul_eq_mul, mul_nonsing_inv_cancel_right _ _ hdet,
      nonsing_inv_mul _ hdet, one_mul, trace_transpose]
    dsimp only [p, t]
    ring
  rw [hcalc] at hV
  exact le_of_sub_nonneg (nonneg_of_mul_nonneg_right (by
    calc
      0 ≤ p * p * (T * P * Tᵀ).trace - p * t * t := hV
      _ = p * (p * (T * P * Tᵀ).trace - t ^ 2) := by ring) hp)

lemma mul_posDef_mul_transpose_eq_zero {m n : ℕ}
    (U : Matrix (Fin m) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosDef) (h : U * Q * Uᵀ = 0) : U = 0 := by
  ext i j
  by_contra hij
  have hi : U i ≠ 0 := fun he => hij (congrFun he j)
  have hpos := hQ.dotProduct_mulVec_pos hi
  have heq : (U * Q * Uᵀ) i i = U i ⬝ᵥ (Q *ᵥ U i) := by
    rw [Matrix.mul_assoc]
    simp only [mul_apply, mulVec, dotProduct, transpose_apply]
  have hz : (U * Q * Uᵀ) i i = 0 := by rw [h]; rfl
  simp only [star_trivial, ← heq, hz, lt_self_iff_false] at hpos

theorem OMA.solution : type_of% @OMA.S_mo_172216.main := by
  intro n m A B hP hQ P Q R C L K
  change P.PosDef at hP
  change Q.PosDef at hQ
  rcases n with _ | n
  · have hAB : A = B := Subsingleton.elim _ _
    simp [L, K, hAB]
  have hp := hP.inv.trace_pos
  have hdetP := (isUnit_iff_isUnit_det P).mp hP.isUnit
  have hdetQ := (isUnit_iff_isUnit_det Q).mp hQ.isUnit
  have hPt : Pᵀ = P := by simpa only [conjTranspose_eq_transpose_of_trivial] using hP.isHermitian.eq
  have hRt : Rᵀ = 1 - B * Aᵀ := by simp [R, transpose_sub, transpose_mul]
  let D := A - B
  let Y := A * Dᵀ
  let E := Yᵀ * P⁻¹ * Y
  let W := Rᵀ * P⁻¹ * R
  have hE : E.PosSemidef := by
    simpa only [E, conjTranspose_eq_transpose_of_trivial] using
      hP.inv.posSemidef.conjTranspose_mul_mul_same Y
  have hD : (D * Dᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose D
  have hR : R = P + Y := by simp only [R, P, Y, D, transpose_sub, Matrix.mul_sub]; abel
  have hQeq : Q = P + Y + Yᵀ - D * Dᵀ := by
    simp only [Q, P, Y, D, transpose_sub, transpose_mul, transpose_transpose, Matrix.sub_mul, Matrix.mul_sub]
    abel
  have hW : W = Q + D * Dᵀ + E := by
    dsimp only [W, E]
    rw [hR, transpose_add, hPt, add_mul, mul_nonsing_inv _ hdetP, add_mul, one_mul,
      mul_add, mul_assoc Yᵀ, nonsing_inv_mul _ hdetP, mul_one, hQeq]
    abel
  have hWpos : W.PosDef := hW ▸ (hQ.add_posSemidef hD).add_posSemidef hE
  have hdetR : IsUnit R.det := by
    have hu := (isUnit_iff_isUnit_det W).mp hWpos.isUnit
    rw [show W = Rᵀ * P⁻¹ * R from rfl, det_mul] at hu
    exact isUnit_of_mul_isUnit_right hu
  have hdetRt : IsUnit Rᵀ.det := by simpa using hdetR
  have hCeq : C = R⁻¹ * P * (R⁻¹)ᵀ := by
    rw [transpose_nonsing_inv, hRt]
  have hCt : Cᵀ = C := by rw [hCeq, transpose_mul, transpose_mul, hPt, transpose_transpose, mul_assoc]
  have hCW : C * W = 1 := by
    rw [hCeq, show W = Rᵀ * P⁻¹ * R from rfl, transpose_nonsing_inv,
      ← mul_assoc, ← mul_assoc, nonsing_inv_mul_cancel_right _ _ hdetRt,
      mul_nonsing_inv_cancel_right _ _ hdetP, nonsing_inv_mul _ hdetR]
  have hqt : (Q⁻¹)ᵀ = Q⁻¹ := by
    rw [transpose_nonsing_inv]
    congr 1
    simpa only [conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian.eq
  let H := Q⁻¹ - C
  have hHt : Hᵀ = H := by simp only [H, transpose_sub, hqt, hCt]
  have hH : (H * Q * H).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, hHt] using
      hQ.posSemidef.mul_mul_conjTranspose_same H
  have hCE : (C * E * C).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, hCt] using
      hE.mul_mul_conjTranspose_same C
  have hgap : Q⁻¹ = C + C * (D * Dᵀ) * C + C * E * C + H * Q * H := by
    have haux : H * Q * H = Q⁻¹ - C - C + C * Q * C := by
      dsimp only [H]
      rw [sub_mul, nonsing_inv_mul _ hdetQ, sub_mul, one_mul, mul_sub,
        mul_assoc C Q, mul_nonsing_inv _ hdetQ, mul_one]
      abel
    have haux2 : C = C * Q * C + C * (D * Dᵀ) * C + C * E * C := by
      have ht := congrArg (fun X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ => X * C) hCW
      rw [hW, mul_add, mul_add, add_mul, add_mul, one_mul] at ht
      exact ht.symm
    rw [haux]
    linear_combination (norm := abel) haux2
  have hDtrace : (C * (D * Dᵀ) * C).trace = (Dᵀ * C ^ 2 * D).trace := by
    rw [pow_two, ← Matrix.mul_assoc C D Dᵀ, Matrix.mul_assoc (C * D) Dᵀ C,
      trace_mul_comm (C * D), ← Matrix.mul_assoc, Matrix.mul_assoc Dᵀ C C]
  have hcs : R⁻¹.trace ^ 2 ≤ P⁻¹.trace * C.trace := by
    rw [hCeq]
    exact trace_cs P R⁻¹ hP hp
  have hgapTrace : Q⁻¹.trace =
      C.trace + (Dᵀ * C ^ 2 * D).trace + (C * E * C).trace + (H * Q * H).trace := by
    nth_rewrite 1 [hgap]
    simp only [trace_add, hDtrace]
  have hbound : K + P⁻¹.trace * (H * Q * H).trace ≤ L := by
    dsimp only [K, L]
    change P⁻¹.trace * (Dᵀ * C ^ 2 * D).trace + _ ≤ _
    rw [hgapTrace]
    nlinarith [mul_nonneg hp.le hCE.trace_nonneg]
  refine ⟨le_trans (le_add_of_nonneg_right (mul_nonneg hp.le hH.trace_nonneg)) hbound, ?_⟩
  constructor
  · intro heq
    have hz : (H * Q * H).trace = 0 := by
      rw [heq, add_le_iff_nonpos_right] at hbound
      exact le_antisymm (nonpos_of_mul_nonpos_right hbound hp) hH.trace_nonneg
    have hHz : H = 0 := mul_posDef_mul_transpose_eq_zero H Q hQ (hHt.symm ▸ hH.trace_eq_zero_iff.mp hz)
    have hQC : Q⁻¹ = C := sub_eq_zero.mp hHz
    have hWQ : W = Q := by
      calc
        W = Q * (C * W) := by
          rw [← hQC, ← Matrix.mul_assoc, mul_nonsing_inv _ hdetQ, one_mul]
        _ = Q := by rw [hCW, mul_one]
    have hzD : (D * Dᵀ).trace = 0 := by
      have he := congrArg trace (hWQ.symm.trans hW)
      simp only [trace_add] at he
      linarith [hD.trace_nonneg, hE.trace_nonneg]
    have hDz : D = 0 := trace_mul_conjTranspose_self_eq_zero_iff.mp
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hzD)
    exact sub_eq_zero.mp hDz
  · intro he
    subst B
    simp [L, K, R, Q, P, pow_two]
