import OMAStatements.S_mo_495692

open Matrix Filter Topology
open scoped ComplexOrder MatrixOrder

namespace OMA.S_mo_495692.Proof

/-! ### Step 1: Positive definite square roots and inverses -/

private lemma posDef_sqrt {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosDef) :
    (CFC.sqrt A).PosDef := by
  have hpsd : (CFC.sqrt A).PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  rw [hpsd.posDef_iff_isUnit]
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  exact isUnit_of_mul_isUnit_left (hsq.symm ▸ hA.isUnit)

private lemma sqrt_mul_sqrt {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosDef) :
    CFC.sqrt A * CFC.sqrt A = A :=
  CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg

private lemma posDef_eq_of_sq_eq {m : ℕ} {P Q : Matrix (Fin m) (Fin m) ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (h : P * P = Q * Q) : P = Q := by
  have h1 : CFC.sqrt (P * P) = P := CFC.sqrt_mul_self P hP.posSemidef.nonneg
  have h2 : CFC.sqrt (Q * Q) = Q := CFC.sqrt_mul_self Q hQ.posSemidef.nonneg
  rw [← h1, h, h2]

private lemma mul_inv_of_posDef {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosDef) :
    A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)

private lemma inv_mul_of_posDef {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosDef) :
    A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)

private lemma inv_sqrt_mul_inv_sqrt {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹ = A⁻¹ := by
  have hS := posDef_sqrt hA
  have hmul : A * ((CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹) = 1 := by
    calc A * ((CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹)
        = (CFC.sqrt A * CFC.sqrt A) * ((CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹) := by
            rw [sqrt_mul_sqrt hA]
      _ = CFC.sqrt A * ((CFC.sqrt A * (CFC.sqrt A)⁻¹) * (CFC.sqrt A)⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mul_inv_of_posDef hS, Matrix.one_mul, mul_inv_of_posDef hS]
  exact (Matrix.inv_eq_right_inv hmul).symm

/-! ### Step 2: Key matrix inequality `S² ≼ T² → S ≼ T` for Hermitian `S` and PD `T` -/

private lemma dotProduct_mul_self_mulVec {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M.IsHermitian) (w : Fin m → ℂ) :
    star w ⬝ᵥ ((M * M) *ᵥ w) = star (M *ᵥ w) ⬝ᵥ (M *ᵥ w) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec, hM.eq]

private lemma posSemidef_sub_of_sq_le {m : ℕ} {S T : Matrix (Fin m) (Fin m) ℂ}
    (hS : S.IsHermitian) (hT : T.PosDef) (h : (T * T - S * S).PosSemidef) :
    (T - S).PosSemidef := by
  let R := CFC.sqrt T
  have hR : R.PosDef := posDef_sqrt hT
  have hR_sq : R * R = T := sqrt_mul_sqrt hT
  have hRi : R⁻¹.PosDef := hR.inv
  have hRi_herm : R⁻¹.IsHermitian := hRi.isHermitian
  have hRi_star : star R⁻¹ = R⁻¹ := hRi_herm.eq
  have hRRi : R * R⁻¹ = 1 := mul_inv_of_posDef hR
  have hRiR : R⁻¹ * R = 1 := inv_mul_of_posDef hR
  let U := R⁻¹ * S * R⁻¹
  have hU : U.IsHermitian := by
    show (R⁻¹ * S * R⁻¹)ᴴ = R⁻¹ * S * R⁻¹
    rw [conjTranspose_mul, conjTranspose_mul, hRi_herm.eq, hS.eq, Matrix.mul_assoc]
  have hconj : star R⁻¹ * (T - S) * R⁻¹ = 1 - U := by
    rw [hRi_star, mul_sub, sub_mul, ← hR_sq]
    have h1 : R⁻¹ * (R * R) * R⁻¹ = 1 := by
      calc R⁻¹ * (R * R) * R⁻¹ = (R⁻¹ * R) * (R * R⁻¹) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hRiR, hRRi, Matrix.one_mul]
    rw [h1]
  rw [← hRi.isUnit.posSemidef_star_left_conjugate_iff, hconj]
  -- Diagonalize `1 - U` using the spectral theorem for `U`
  have hdiag : (1 : Matrix (Fin m) (Fin m) ℂ) - U =
      Unitary.conjStarAlgAut ℂ _ hU.eigenvectorUnitary
        (diagonal (fun i => ((1 - hU.eigenvalues i : ℝ) : ℂ))) := by
    conv_lhs => rw [hU.spectral_theorem]
    rw [← map_one (Unitary.conjStarAlgAut ℂ _ hU.eigenvectorUnitary), ← map_sub]
    congr 1
    ext r c
    by_cases hrc : r = c <;> simp [hrc, Complex.ofReal_sub]
  rw [hdiag, Unitary.conjStarAlgAut_apply,
    Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff, posSemidef_diagonal_iff]
  intro i
  rw [Complex.nonneg_iff]
  simp only [Complex.ofReal_re, Complex.ofReal_im, and_true]
  set lam : ℝ := hU.eigenvalues i
  set v : Fin m → ℂ := ⇑(hU.eigenvectorBasis i)
  have hv_ne : v ≠ 0 := by
    have hne : hU.eigenvectorBasis i ≠ 0 := hU.eigenvectorBasis.orthonormal.ne_zero i
    exact (WithLp.ofLp_eq_zero 2).ne.2 hne
  have hv_eig : U *ᵥ v = (lam : ℂ) • v := by
    simpa [lam, v, RCLike.real_smul_eq_coe_smul] using hU.mulVec_eigenvectorBasis i
  set w : Fin m → ℂ := R⁻¹ *ᵥ v
  have hw_ne : w ≠ 0 := by
    intro hw
    exact hv_ne ((mulVec_injective_of_isUnit hRi.isUnit).eq_iff' (mulVec_zero _) |>.mp hw)
  have hTw : T *ᵥ w = R *ᵥ v := by
    dsimp only [w]
    rw [← hR_sq, mulVec_mulVec, Matrix.mul_assoc, hRRi, Matrix.mul_one]
  have hSw : S *ᵥ w = (lam : ℂ) • (T *ᵥ w) := by
    have hRUR : R * U * R = S := by
      dsimp only [U]
      calc R * (R⁻¹ * S * R⁻¹) * R
          = (R * R⁻¹) * S * (R⁻¹ * R) := by simp only [Matrix.mul_assoc]
        _ = S := by rw [hRRi, hRiR, Matrix.one_mul, Matrix.mul_one]
    calc S *ᵥ w = (R * U * R) *ᵥ (R⁻¹ *ᵥ v) := by rw [hRUR]
      _ = R *ᵥ (U *ᵥ ((R * R⁻¹) *ᵥ v)) := by simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = R *ᵥ (U *ᵥ v) := by rw [hRRi, one_mulVec]
      _ = R *ᵥ ((lam : ℂ) • v) := by rw [hv_eig]
      _ = (lam : ℂ) • (R *ᵥ v) := by rw [mulVec_smul]
      _ = (lam : ℂ) • (T *ᵥ w) := by rw [hTw]
  have hTw_ne : T *ᵥ w ≠ 0 := by
    intro h0
    exact hw_ne ((mulVec_injective_of_isUnit hT.isUnit).eq_iff' (mulVec_zero _) |>.mp h0)
  have hq : 0 ≤ (star w ⬝ᵥ ((T * T - S * S) *ᵥ w)).re := h.re_dotProduct_nonneg w
  have hcalc : star w ⬝ᵥ ((T * T - S * S) *ᵥ w) =
      (((1 - lam ^ 2 : ℝ) : ℂ)) * (star (T *ᵥ w) ⬝ᵥ (T *ᵥ w)) := by
    rw [sub_mulVec, dotProduct_sub,
      dotProduct_mul_self_mulVec hT.isHermitian w,
      dotProduct_mul_self_mulVec hS w, hSw, star_smul, smul_dotProduct, dotProduct_smul]
    simp only [RCLike.star_def, Complex.conj_ofReal, smul_eq_mul, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_pow]
    ring
  rw [hcalc] at hq
  have hnorm_pos : 0 < (star (T *ᵥ w) ⬝ᵥ (T *ᵥ w)).re := by
    simpa [one_mulVec] using (PosDef.one (R := ℂ) (n := Fin m)).re_dotProduct_pos hTw_ne
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hq
  have h1 : 0 ≤ 1 - lam ^ 2 := nonneg_of_mul_nonneg_left hq hnorm_pos
  nlinarith

/-! ### Step 3: PD geometric mean existence, uniqueness, and Ando maximality -/

private noncomputable def pdGeomMean {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  CFC.sqrt A * CFC.sqrt ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) * CFC.sqrt A

private lemma pdGeomMean_isPDGeomMean {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) :
    IsPDGeomMean A B (pdGeomMean A B) := by
  let S := CFC.sqrt A
  have hS : S.PosDef := posDef_sqrt hA
  have hSi : S⁻¹.PosDef := hS.inv
  let C := S⁻¹ * B * S⁻¹
  have hC : C.PosDef := by
    have : star S⁻¹ * B * S⁻¹ = C := by rw [star_eq_conjTranspose, hSi.isHermitian.eq]
    rw [← this]
    exact hSi.isUnit.posDef_star_left_conjugate_iff.mpr hB
  let R := CFC.sqrt C
  have hR : R.PosDef := posDef_sqrt hC
  have hG : (S * R * S).PosDef := by
    have : star S * R * S = S * R * S := by rw [star_eq_conjTranspose, hS.isHermitian.eq]
    rw [← this]
    exact hS.isUnit.posDef_star_left_conjugate_iff.mpr hR
  refine ⟨hG, ?_⟩
  change (S * R * S) * A⁻¹ * (S * R * S) = B
  rw [← inv_sqrt_mul_inv_sqrt hA]
  calc (S * R * S) * (S⁻¹ * S⁻¹) * (S * R * S)
      = S * R * (S * S⁻¹) * (S⁻¹ * S) * R * S := by simp only [Matrix.mul_assoc]
    _ = S * (R * R) * S := by
          rw [mul_inv_of_posDef hS, inv_mul_of_posDef hS, Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = S * (S⁻¹ * B * S⁻¹) * S := by rw [sqrt_mul_sqrt hC]
    _ = (S * S⁻¹) * B * (S⁻¹ * S) := by simp only [Matrix.mul_assoc]
    _ = B := by rw [mul_inv_of_posDef hS, inv_mul_of_posDef hS, Matrix.one_mul, Matrix.mul_one]

private lemma pdGeomMean_unique {m : ℕ} {A B X : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hX : IsPDGeomMean A B X) :
    X = pdGeomMean A B := by
  let S := CFC.sqrt A
  have hS : S.PosDef := posDef_sqrt hA
  have hSi : S⁻¹.PosDef := hS.inv
  let C := S⁻¹ * B * S⁻¹
  have hC : C.PosDef := by
    have : star S⁻¹ * B * S⁻¹ = C := by rw [star_eq_conjTranspose, hSi.isHermitian.eq]
    rw [← this]
    exact hSi.isUnit.posDef_star_left_conjugate_iff.mpr hB
  let R := CFC.sqrt C
  have hR : R.PosDef := posDef_sqrt hC
  let Z := S⁻¹ * X * S⁻¹
  have hZ : Z.PosDef := by
    have : star S⁻¹ * X * S⁻¹ = Z := by rw [star_eq_conjTranspose, hSi.isHermitian.eq]
    rw [← this]
    exact hSi.isUnit.posDef_star_left_conjugate_iff.mpr hX.1
  have hZ_sq : Z * Z = R * R := by
    rw [sqrt_mul_sqrt hC]
    calc Z * Z = S⁻¹ * X * (S⁻¹ * S⁻¹) * X * S⁻¹ := by
            dsimp only [Z]; simp only [Matrix.mul_assoc]
      _ = S⁻¹ * (X * A⁻¹ * X) * S⁻¹ := by
            rw [inv_sqrt_mul_inv_sqrt hA]; simp only [Matrix.mul_assoc]
      _ = S⁻¹ * B * S⁻¹ := by rw [hX.2]
  have hZR : Z = R := posDef_eq_of_sq_eq hZ hR hZ_sq
  change X = S * R * S
  rw [← hZR]
  dsimp only [Z]
  calc X = (S * S⁻¹) * X * (S⁻¹ * S) := by
          rw [mul_inv_of_posDef hS, inv_mul_of_posDef hS, Matrix.one_mul, Matrix.mul_one]
    _ = S * (S⁻¹ * X * S⁻¹) * S := by simp only [Matrix.mul_assoc]

private lemma mem_andoSet_iff_of_posDef {m : ℕ} {A B X : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.PosDef) (hX : X.IsHermitian) :
    X ∈ AndoSet A B ↔ (B - X * A⁻¹ * X).PosSemidef := by
  let _ : Invertible A := hA.isUnit.invertible
  simp only [AndoSet, Set.mem_ofPred_eq, hX, true_and]
  have h := PosDef.fromBlocks₁₁ X B hA
  rwa [hX.eq] at h

private lemma pdGeomMean_mem_andoSet {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) :
    pdGeomMean A B ∈ AndoSet A B := by
  have hG := pdGeomMean_isPDGeomMean hA hB
  rw [mem_andoSet_iff_of_posDef hA hG.1.isHermitian, hG.2, sub_self]
  exact PosSemidef.zero

private lemma pdGeomMean_greatest {m : ℕ} {A B X : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hX : X ∈ AndoSet A B) :
    LoewnerLE X (pdGeomMean A B) := by
  have hschur : (B - X * A⁻¹ * X).PosSemidef :=
    (mem_andoSet_iff_of_posDef hA hX.1).mp hX
  let S := CFC.sqrt A
  have hS : S.PosDef := posDef_sqrt hA
  have hSi : S⁻¹.PosDef := hS.inv
  let C := S⁻¹ * B * S⁻¹
  have hC : C.PosDef := by
    have : star S⁻¹ * B * S⁻¹ = C := by rw [star_eq_conjTranspose, hSi.isHermitian.eq]
    rw [← this]
    exact hSi.isUnit.posDef_star_left_conjugate_iff.mpr hB
  let R := CFC.sqrt C
  have hR : R.PosDef := posDef_sqrt hC
  let X' := S⁻¹ * X * S⁻¹
  have hX'_herm : X'.IsHermitian := by
    show (S⁻¹ * X * S⁻¹)ᴴ = S⁻¹ * X * S⁻¹
    rw [conjTranspose_mul, conjTranspose_mul, hSi.isHermitian.eq, hX.1.eq, Matrix.mul_assoc]
  have hsq : (R * R - X' * X').PosSemidef := by
    have hconj := hschur.conjTranspose_mul_mul_same S⁻¹
    rw [hSi.isHermitian.eq] at hconj
    have heq : S⁻¹ * (B - X * A⁻¹ * X) * S⁻¹ = R * R - X' * X' := by
      rw [sqrt_mul_sqrt hC, mul_sub, sub_mul]
      congr 1
      dsimp only [X']
      rw [← inv_sqrt_mul_inv_sqrt hA]
      simp only [S, Matrix.mul_assoc]
    rwa [heq] at hconj
  have hle : (R - X').PosSemidef := posSemidef_sub_of_sq_le hX'_herm hR hsq
  have hback := hle.conjTranspose_mul_mul_same S
  rw [hS.isHermitian.eq] at hback
  have heq2 : S * (R - X') * S = pdGeomMean A B - X := by
    rw [mul_sub, sub_mul]
    congr 1
    dsimp only [X']
    calc S * (S⁻¹ * X * S⁻¹) * S
        = (S * S⁻¹) * X * (S⁻¹ * S) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [mul_inv_of_posDef hS, inv_mul_of_posDef hS, Matrix.one_mul, Matrix.mul_one]
  rwa [heq2] at hback

/-! ### Step 4: Regularization, monotonicity, convergence, and closedness -/

private lemma posSemidef_fromBlocks_zero {m : ℕ} {P Q : Matrix (Fin m) (Fin m) ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    (fromBlocks P 0 0 Q).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · show (fromBlocks P 0 0 Q)ᴴ = fromBlocks P 0 0 Q
    rw [fromBlocks_conjTranspose, conjTranspose_zero, hP.isHermitian.eq, hQ.isHermitian.eq]
  · have hstar : star v = Sum.elim (star (v ∘ Sum.inl)) (star (v ∘ Sum.inr)) := by
      ext i; cases i <;> rfl
    rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add, hstar]
    have hdot : Sum.elim (star (v ∘ Sum.inl)) (star (v ∘ Sum.inr)) ⬝ᵥ
        Sum.elim (P *ᵥ (v ∘ Sum.inl)) (Q *ᵥ (v ∘ Sum.inr)) =
        star (v ∘ Sum.inl) ⬝ᵥ (P *ᵥ (v ∘ Sum.inl)) +
        star (v ∘ Sum.inr) ⬝ᵥ (Q *ᵥ (v ∘ Sum.inr)) := by
      simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [hdot]
    exact add_nonneg (hP.dotProduct_mulVec_nonneg _) (hQ.dotProduct_mulVec_nonneg _)

private lemma andoSet_mono {m : ℕ} {A₁ A₂ B₁ B₂ : Matrix (Fin m) (Fin m) ℂ}
    (hA : (A₂ - A₁).PosSemidef) (hB : (B₂ - B₁).PosSemidef) :
    AndoSet A₁ B₁ ⊆ AndoSet A₂ B₂ := by
  intro X hX
  refine ⟨hX.1, ?_⟩
  have hadd : fromBlocks A₂ X X B₂ =
      fromBlocks A₁ X X B₁ + fromBlocks (A₂ - A₁) 0 0 (B₂ - B₁) := by
    rw [fromBlocks_add]
    simp
  rw [hadd]
  exact hX.2.add (posSemidef_fromBlocks_zero hA hB)

private lemma posDef_add_smul_one {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    (A + (ε : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).PosDef := by
  have h1 : ((ε : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).PosDef := by
    have h := (PosDef.one (R := ℂ) (n := Fin m)).smul hε
    simpa [Complex.real_smul] using h
  exact PosDef.posSemidef_add hA h1

private lemma posSemidef_smul_one {m : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)).PosSemidef := by
  have h := (PosSemidef.one (R := ℂ) (n := Fin m)).smul hc
  simpa [Complex.real_smul] using h

private lemma tendsto_nhdsGT_of_monotoneOn_bddBelow {f : ℝ → ℝ}
    (hmono : MonotoneOn f (Set.Ioi 0)) (hbdd : BddBelow (f '' Set.Ioi 0)) :
    ∃ L : ℝ, Tendsto f (𝓝[>] 0) (𝓝 L) := by
  refine ⟨sInf (f '' Set.Ioi 0), tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact lt_of_lt_of_le ha (csInf_le hbdd ⟨x, hx, rfl⟩)
  · have hne : (f '' Set.Ioi 0).Nonempty := ⟨f 1, 1, Set.mem_Ioi.mpr zero_lt_one, rfl⟩
    obtain ⟨_, ⟨δ, hδ, rfl⟩, hδb⟩ := exists_lt_of_csInf_lt hne hb
    filter_upwards [Ioo_mem_nhdsGT hδ] with x hx
    exact lt_of_le_of_lt (hmono hx.1 hδ hx.2.le) hδb

private lemma quad_single_add_smul {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    (i j : Fin m) (c : ℂ) :
    star (Pi.single i 1 + c • Pi.single j 1) ⬝ᵥ
      (M *ᵥ (Pi.single i 1 + c • Pi.single j 1)) =
      M i i + c * M i j + star c * M j i + star c * c * M j j := by
  rw [star_add, star_smul, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
    smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct]
  have hstar_single : ∀ k : Fin m, star (Pi.single k (1 : ℂ) : Fin m → ℂ) = Pi.single k 1 := by
    intro k; ext r; by_cases hr : r = k <;> simp [hr]
  simp only [hstar_single, mulVec_single_one, single_dotProduct, one_mul, col_apply, smul_eq_mul]
  ring

private lemma hermitian_entry_polarization {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M.IsHermitian) (i j : Fin m) :
    M i j =
      ((((star (Pi.single i 1 + Pi.single j 1) ⬝ᵥ
            (M *ᵥ (Pi.single i 1 + Pi.single j 1))).re -
          (star (Pi.single i 1 + (-1 : ℂ) • Pi.single j 1) ⬝ᵥ
            (M *ᵥ (Pi.single i 1 + (-1 : ℂ) • Pi.single j 1))).re) / 4 : ℝ) : ℂ) +
      ((((star (Pi.single i 1 + (-Complex.I) • Pi.single j 1) ⬝ᵥ
            (M *ᵥ (Pi.single i 1 + (-Complex.I) • Pi.single j 1))).re -
          (star (Pi.single i 1 + Complex.I • Pi.single j 1) ⬝ᵥ
            (M *ᵥ (Pi.single i 1 + Complex.I • Pi.single j 1))).re) / 4 : ℝ) : ℂ) * Complex.I := by
  have h1 := quad_single_add_smul (M := M) i j 1
  have h2 := quad_single_add_smul (M := M) i j (-1)
  have h3 := quad_single_add_smul (M := M) i j (-Complex.I)
  have h4 := quad_single_add_smul (M := M) i j Complex.I
  rw [one_smul] at h1
  rw [h1, h2, h3, h4]
  have hji : M j i = star (M i j) := by
    have := congr_fun (congr_fun hM.eq j) i
    simpa [conjTranspose_apply] using this.symm
  rw [hji]
  apply Complex.ext <;> simp [RCLike.star_def] <;> ring

private lemma tendsto_dotProduct_mulVec {ι : Type*} [Fintype ι]
    {f : ℝ → Matrix ι ι ℂ} {M : Matrix ι ι ℂ}
    (hlim : Tendsto f (𝓝[>] 0) (𝓝 M)) (v : ι → ℂ) :
    Tendsto (fun ε => star v ⬝ᵥ (f ε *ᵥ v)) (𝓝[>] 0) (𝓝 (star v ⬝ᵥ (M *ᵥ v))) := by
  have hentry : ∀ i j, Tendsto (fun ε => f ε i j) (𝓝[>] 0) (𝓝 (M i j)) := fun i j =>
    (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hlim) i)) j
  simp only [dotProduct, mulVec]
  refine tendsto_finsetSum _ fun i _ => ?_
  refine Tendsto.mul tendsto_const_nhds ?_
  refine tendsto_finsetSum _ fun j _ => ?_
  exact (hentry i j).mul tendsto_const_nhds

private lemma posSemidef_of_tendsto {ι : Type*} [Fintype ι]
    {f : ℝ → Matrix ι ι ℂ} {M : Matrix ι ι ℂ}
    (hf : ∀ᶠ ε in 𝓝[>] 0, (f ε).PosSemidef)
    (hlim : Tendsto f (𝓝[>] 0) (𝓝 M)) :
    M.PosSemidef := by
  have hentry : ∀ i j, Tendsto (fun ε => f ε i j) (𝓝[>] 0) (𝓝 (M i j)) := fun i j =>
    (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hlim) i)) j
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    rw [conjTranspose_apply]
    have h1 : Tendsto (fun ε => star (f ε j i)) (𝓝[>] 0) (𝓝 (star (M j i))) :=
      (hentry j i).star
    have h2 : Tendsto (fun ε => star (f ε j i)) (𝓝[>] 0) (𝓝 (M i j)) := by
      refine (hentry i j).congr' ?_
      filter_upwards [hf] with ε hε
      have := congr_fun (congr_fun hε.isHermitian.eq i) j
      simpa [conjTranspose_apply] using this.symm
    exact tendsto_nhds_unique h1 h2
  · have hq := tendsto_dotProduct_mulVec hlim v
    rw [Complex.nonneg_iff]
    refine ⟨?_, ?_⟩
    · refine ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hq) ?_
      filter_upwards [hf] with ε hε
      exact (Complex.nonneg_iff.mp (hε.dotProduct_mulVec_nonneg v)).1
    · have him : Tendsto (fun ε => (star v ⬝ᵥ (f ε *ᵥ v)).im) (𝓝[>] 0)
          (𝓝 (star v ⬝ᵥ (M *ᵥ v)).im) :=
        Complex.continuous_im.continuousAt.tendsto.comp hq
      have hzero : Tendsto (fun ε => (star v ⬝ᵥ (f ε *ᵥ v)).im) (𝓝[>] 0) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hf] with ε hε
        exact (Complex.nonneg_iff.mp (hε.dotProduct_mulVec_nonneg v)).2
      exact (tendsto_nhds_unique him hzero).symm

end OMA.S_mo_495692.Proof

open OMA.S_mo_495692 OMA.S_mo_495692.Proof

theorem OMA.solution : type_of% @OMA.S_mo_495692.main := by
  intro m A B hA hB
  let Aε : ℝ → Matrix (Fin m) (Fin m) ℂ := fun ε => A + (ε : ℂ) • 1
  let Bε : ℝ → Matrix (Fin m) (Fin m) ℂ := fun ε => B + (ε : ℂ) • 1
  have hAε : ∀ {ε : ℝ}, 0 < ε → (Aε ε).PosDef := fun hε => posDef_add_smul_one hA hε
  have hBε : ∀ {ε : ℝ}, 0 < ε → (Bε ε).PosDef := fun hε => posDef_add_smul_one hB hε
  let g₀ : ℝ → Matrix (Fin m) (Fin m) ℂ := fun ε => pdGeomMean (Aε ε) (Bε ε)
  have hg₀_gm : ∀ ε : ℝ, 0 < ε → IsPDGeomMean (Aε ε) (Bε ε) (g₀ ε) :=
    fun ε hε => pdGeomMean_isPDGeomMean (hAε hε) (hBε hε)
  -- Monotonicity of g₀ in the Loewner order on (0, ∞)
  have hg₀_mono : ∀ {ε₁ ε₂ : ℝ}, 0 < ε₁ → ε₁ ≤ ε₂ → LoewnerLE (g₀ ε₁) (g₀ ε₂) := by
    intro ε₁ ε₂ hε₁ hle
    have hε₂ : 0 < ε₂ := lt_of_lt_of_le hε₁ hle
    have hsubA : (Aε ε₂ - Aε ε₁).PosSemidef := by
      have : Aε ε₂ - Aε ε₁ = ((ε₂ - ε₁ : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
        simp [Aε, Complex.ofReal_sub, sub_smul]
      rw [this]
      exact posSemidef_smul_one (sub_nonneg.mpr hle)
    have hsubB : (Bε ε₂ - Bε ε₁).PosSemidef := by
      have : Bε ε₂ - Bε ε₁ = ((ε₂ - ε₁ : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
        simp [Bε, Complex.ofReal_sub, sub_smul]
      rw [this]
      exact posSemidef_smul_one (sub_nonneg.mpr hle)
    exact pdGeomMean_greatest (hAε hε₂) (hBε hε₂)
      (andoSet_mono hsubA hsubB (pdGeomMean_mem_andoSet (hAε hε₁) (hBε hε₁)))
  -- Convergence of quadratic forms q_v(ε) as ε → 0⁺
  have hq_conv : ∀ v : Fin m → ℂ,
      ∃ L : ℝ, Tendsto (fun ε => (star v ⬝ᵥ (g₀ ε *ᵥ v)).re) (𝓝[>] 0) (𝓝 L) := by
    intro v
    apply tendsto_nhdsGT_of_monotoneOn_bddBelow
    · intro ε₁ hε₁ ε₂ hε₂ hle
      have hdiff : ((g₀ ε₂ - g₀ ε₁)).PosSemidef := hg₀_mono hε₁ hle
      have hnn := hdiff.re_dotProduct_nonneg v
      simp only [sub_mulVec, dotProduct_sub, RCLike.re_to_complex, Complex.sub_re] at hnn
      linarith
    · refine ⟨0, ?_⟩
      rintro _ ⟨ε, hε, rfl⟩
      exact (hg₀_gm ε hε).1.posSemidef.re_dotProduct_nonneg v
  -- Convergence of every entry g₀ ε i j as ε → 0⁺ via complex polarization
  have hentry_conv : ∀ i j : Fin m,
      ∃ z : ℂ, Tendsto (fun ε => g₀ ε i j) (𝓝[>] 0) (𝓝 z) := by
    intro i j
    obtain ⟨L₁, hL₁⟩ := hq_conv (Pi.single i 1 + Pi.single j 1)
    obtain ⟨L₂, hL₂⟩ := hq_conv (Pi.single i 1 + (-1 : ℂ) • Pi.single j 1)
    obtain ⟨L₃, hL₃⟩ := hq_conv (Pi.single i 1 + (-Complex.I) • Pi.single j 1)
    obtain ⟨L₄, hL₄⟩ := hq_conv (Pi.single i 1 + Complex.I • Pi.single j 1)
    refine ⟨(((L₁ - L₂) / 4 : ℝ) : ℂ) + (((L₃ - L₄) / 4 : ℝ) : ℂ) * Complex.I, ?_⟩
    have hcomb : Tendsto (fun ε =>
        (((((star (Pi.single i 1 + Pi.single j 1) ⬝ᵥ
              (g₀ ε *ᵥ (Pi.single i 1 + Pi.single j 1))).re -
            (star (Pi.single i 1 + (-1 : ℂ) • Pi.single j 1) ⬝ᵥ
              (g₀ ε *ᵥ (Pi.single i 1 + (-1 : ℂ) • Pi.single j 1))).re) / 4 : ℝ) : ℂ) +
         ((((star (Pi.single i 1 + (-Complex.I) • Pi.single j 1) ⬝ᵥ
              (g₀ ε *ᵥ (Pi.single i 1 + (-Complex.I) • Pi.single j 1))).re -
            (star (Pi.single i 1 + Complex.I • Pi.single j 1) ⬝ᵥ
              (g₀ ε *ᵥ (Pi.single i 1 + Complex.I • Pi.single j 1))).re) / 4 : ℝ) : ℂ) *
            Complex.I))
        (𝓝[>] 0)
        (𝓝 ((((L₁ - L₂) / 4 : ℝ) : ℂ) + (((L₃ - L₄) / 4 : ℝ) : ℂ) * Complex.I)) := by
      have hA_lim := Complex.continuous_ofReal.continuousAt.tendsto.comp ((hL₁.sub hL₂).div_const 4)
      have hB_lim := Complex.continuous_ofReal.continuousAt.tendsto.comp ((hL₃.sub hL₄).div_const 4)
      exact hA_lim.add (hB_lim.mul tendsto_const_nhds)
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hermitian_entry_polarization (hg₀_gm ε hε).1.isHermitian i j).symm
  -- Assemble the limit matrix G
  choose G₀ hG_entry using hentry_conv
  let G : Matrix (Fin m) (Fin m) ℂ := Matrix.of G₀
  have hG_lim : Tendsto g₀ (𝓝[>] 0) (𝓝 G) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hG_entry i j
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  -- 1. G ∈ AndoSet A B
  · have hG_psd : G.PosSemidef := by
      refine posSemidef_of_tendsto ?_ hG_lim
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (hg₀_gm ε hε).1.posSemidef
    have hAε_lim : Tendsto Aε (𝓝[>] 0) (𝓝 A) := by
      refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
      have h0 : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝 0) :=
        (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa [Aε] using tendsto_const_nhds.add (h0.mul tendsto_const_nhds)
    have hBε_lim : Tendsto Bε (𝓝[>] 0) (𝓝 B) := by
      refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
      have h0 : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝 0) :=
        (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa [Bε] using tendsto_const_nhds.add (h0.mul tendsto_const_nhds)
    have hblock_lim : Tendsto (fun ε => fromBlocks (Aε ε) (g₀ ε) (g₀ ε) (Bε ε))
        (𝓝[>] 0) (𝓝 (fromBlocks A G G B)) := by
      refine tendsto_pi_nhds.mpr fun r => tendsto_pi_nhds.mpr fun c => ?_
      cases r <;> cases c
      · exact (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hAε_lim) _)) _
      · exact hG_entry _ _
      · exact hG_entry _ _
      · exact (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hBε_lim) _)) _
    have hblock_psd : (fromBlocks A G G B).PosSemidef := by
      refine posSemidef_of_tendsto ?_ hblock_lim
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (pdGeomMean_mem_andoSet (hAε hε) (hBε hε)).2
    exact ⟨hG_psd.isHermitian, hblock_psd⟩
  -- 2. ∀ X ∈ AndoSet A B, LoewnerLE X G
  · intro X hX
    have hsub_lim : Tendsto (fun ε => g₀ ε - X) (𝓝[>] 0) (𝓝 (G - X)) :=
      hG_lim.sub tendsto_const_nhds
    refine posSemidef_of_tendsto ?_ hsub_lim
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hA' : (Aε ε - A).PosSemidef := by
      simp only [Aε, add_sub_cancel_left]
      exact posSemidef_smul_one hε.le
    have hB' : (Bε ε - B).PosSemidef := by
      simp only [Bε, add_sub_cancel_left]
      exact posSemidef_smul_one hε.le
    exact pdGeomMean_greatest (hAε hε) (hBε hε) (andoSet_mono hA' hB' hX)
  -- 3. ∀ ε > 0, ∃ X, IsPDGeomMean (A + ε•1) (B + ε•1) X
  · exact fun ε hε => ⟨g₀ ε, hg₀_gm ε hε⟩
  -- 4. ∀ g, (∀ ε > 0, IsPDGeomMean ... (g ε)) → Tendsto g (𝓝[>] 0) (𝓝 G)
  · intro g hg
    refine hG_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (pdGeomMean_unique (hAε hε) (hBε hε) (hg ε hε)).symm
