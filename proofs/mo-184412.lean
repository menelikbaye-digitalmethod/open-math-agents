import OMAStatements.S_mo_184412

/-!
Proof of MathOverflow #184412: properties of the matrix geometric mean
`G = A^{1/2} (A^{-1/2} M A^{-1/2})^{1/2} A^{1/2}` for `A = -H⁻¹`, where `(-H)` and `M`
are real symmetric positive definite matrices.
-/

namespace OMA.P_mo_184412

open Matrix
open scoped MatrixOrder

private lemma posDef_sqrt {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.PosDef) : (CFC.sqrt A).PosDef := by
  have hB_psd : (CFC.sqrt A).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hsq : CFC.sqrt A * CFC.sqrt A = A :=
    CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.mpr hA.posSemidef)
  have hdet : (CFC.sqrt A).det ≠ 0 := by
    intro h0
    have hd : A.det = 0 := by rw [← hsq, Matrix.det_mul, h0, mul_zero]
    exact hA.det_pos.ne' hd
  exact hB_psd.isHermitian.posDef_iff_eigenvalues_pos.mpr fun i =>
    lt_of_le_of_ne (hB_psd.eigenvalues_nonneg i) fun hi =>
      hdet (by
        rw [hB_psd.isHermitian.det_eq_prod_eigenvalues]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]))

private lemma mul_inv_cancel_of_posDef {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A hA.det_pos.ne'.isUnit

private lemma inv_mul_cancel_of_posDef {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A hA.det_pos.ne'.isUnit

private lemma inv_inv_of_posDef {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) : A⁻¹⁻¹ = A := by
  calc A⁻¹⁻¹ = A⁻¹⁻¹ * (A⁻¹ * A) := by rw [inv_mul_cancel_of_posDef hA, mul_one]
    _ = (A⁻¹⁻¹ * A⁻¹) * A := by rw [mul_assoc]
    _ = A := by rw [inv_mul_cancel_of_posDef hA.inv, one_mul]

private lemma posDef_conj_right {n : Type} [Fintype n] [DecidableEq n]
    {X B : Matrix n n ℝ} (hX : X.PosDef) (hB : B.PosDef) : (B * X * B).PosDef := by
  have h := hX.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hB.isUnit)
  rwa [hB.isHermitian.eq] at h

private lemma posDef_conj_left {n : Type} [Fintype n] [DecidableEq n]
    {X B : Matrix n n ℝ} (hX : X.PosDef) (hB : B.PosDef) : (B * X * B).PosDef :=
  posDef_conj_right hX hB

private lemma posDef_geomMean_and_riccati {n : Type} [Fintype n] [DecidableEq n]
    {A M : Matrix n n ℝ} (hA : A.PosDef) (hM : M.PosDef) :
    (OMA.S_mo_184412.geomMean A M).PosDef ∧
      OMA.S_mo_184412.geomMean A M * A⁻¹ * OMA.S_mo_184412.geomMean A M = M := by
  dsimp [OMA.S_mo_184412.geomMean]
  set B := CFC.sqrt A
  have hB : B.PosDef := posDef_sqrt hA
  have hBi : B⁻¹.PosDef := hB.inv
  have hS : (B⁻¹ * M * B⁻¹).PosDef := posDef_conj_right hM hBi
  have hR : (CFC.sqrt (B⁻¹ * M * B⁻¹)).PosDef := posDef_sqrt hS
  have hG : (B * CFC.sqrt (B⁻¹ * M * B⁻¹) * B).PosDef := posDef_conj_right hR hB
  refine ⟨hG, ?_⟩
  have hBB : B * B = A := CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.mpr hA.posSemidef)
  have hRR : CFC.sqrt (B⁻¹ * M * B⁻¹) * CFC.sqrt (B⁻¹ * M * B⁻¹) = B⁻¹ * M * B⁻¹ :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr hS.posSemidef)
  have hAi : A⁻¹ = B⁻¹ * B⁻¹ := by
    rw [← hBB, Matrix.mul_inv_rev]
  calc (B * CFC.sqrt (B⁻¹ * M * B⁻¹) * B) * A⁻¹ * (B * CFC.sqrt (B⁻¹ * M * B⁻¹) * B)
      = B * CFC.sqrt (B⁻¹ * M * B⁻¹) * (B * B⁻¹) * (B⁻¹ * B) * CFC.sqrt (B⁻¹ * M * B⁻¹) * B := by
        rw [hAi]; simp only [mul_assoc]
    _ = B * (CFC.sqrt (B⁻¹ * M * B⁻¹) * CFC.sqrt (B⁻¹ * M * B⁻¹)) * B := by
        rw [mul_inv_cancel_of_posDef hB, inv_mul_cancel_of_posDef hB]
        simp only [mul_one, mul_assoc]
    _ = (B * B⁻¹) * M * (B⁻¹ * B) := by
        rw [hRR]; simp only [mul_assoc]
    _ = M := by
        rw [mul_inv_cancel_of_posDef hB, inv_mul_cancel_of_posDef hB, one_mul, mul_one]

private lemma geomMean_unique {n : Type} [Fintype n] [DecidableEq n]
    {A M X : Matrix n n ℝ} (hA : A.PosDef) (hM : M.PosDef) (hX : X.PosDef)
    (hRic : X * A⁻¹ * X = M) : X = OMA.S_mo_184412.geomMean A M := by
  dsimp [OMA.S_mo_184412.geomMean]
  set B := CFC.sqrt A
  have hB : B.PosDef := posDef_sqrt hA
  have hBi : B⁻¹.PosDef := hB.inv
  have hS : (B⁻¹ * M * B⁻¹).PosDef := posDef_conj_right hM hBi
  have hY : (B⁻¹ * X * B⁻¹).PosDef := posDef_conj_right hX hBi
  have hBB : B * B = A := CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.mpr hA.posSemidef)
  have hY_sq : (B⁻¹ * X * B⁻¹) * (B⁻¹ * X * B⁻¹) = B⁻¹ * M * B⁻¹ := by
    have hBi_sq : B⁻¹ * B⁻¹ = A⁻¹ := by rw [← hBB, Matrix.mul_inv_rev]
    calc (B⁻¹ * X * B⁻¹) * (B⁻¹ * X * B⁻¹)
        = B⁻¹ * (X * (B⁻¹ * B⁻¹) * X) * B⁻¹ := by simp only [mul_assoc]
      _ = B⁻¹ * M * B⁻¹ := by rw [hBi_sq, hRic]
  have hY_eq : CFC.sqrt (B⁻¹ * M * B⁻¹) = B⁻¹ * X * B⁻¹ :=
    (CFC.sqrt_eq_iff (B⁻¹ * M * B⁻¹) (B⁻¹ * X * B⁻¹)
      (Matrix.nonneg_iff_posSemidef.mpr hS.posSemidef)
      (Matrix.nonneg_iff_posSemidef.mpr hY.posSemidef)).mpr hY_sq
  rw [hY_eq]
  calc X = (B * B⁻¹) * X * (B⁻¹ * B) := by
        rw [mul_inv_cancel_of_posDef hB, inv_mul_cancel_of_posDef hB, one_mul, mul_one]
    _ = B * (B⁻¹ * X * B⁻¹) * B := by simp only [mul_assoc]

private lemma commute_geomMean_parts {n : Type} [Fintype n] [DecidableEq n]
    {H M : Matrix n n ℝ} (hH : (-H).PosDef) (hM : M.PosDef) (hHM : H * M = M * H) :
    let A : Matrix n n ℝ := (-H)⁻¹
    let G : Matrix n n ℝ := OMA.S_mo_184412.geomMean A M
    G * G = A * M ∧
      ∀ (v : n → ℝ) (α μ : ℝ), A *ᵥ v = α • v → M *ᵥ v = μ • v →
        G *ᵥ v = Real.sqrt (α * μ) • v := by
  intro A G
  have hA : A.PosDef := hH.inv
  have hB : (CFC.sqrt A).PosDef := posDef_sqrt hA
  set B := CFC.sqrt A
  have hnegHM : (-H) * M = M * (-H) := by rw [neg_mul, mul_neg, hHM]
  have hAM : Commute A M := by
    show A * M = M * A
    calc A * M = A * (M * ((-H) * A)) := by rw [mul_inv_cancel_of_posDef hH, mul_one]
      _ = A * ((M * (-H)) * A) := by simp only [mul_assoc]
      _ = A * (((-H) * M) * A) := by rw [hnegHM]
      _ = (A * (-H)) * M * A := by simp only [mul_assoc]
      _ = M * A := by rw [inv_mul_cancel_of_posDef hH, one_mul]
  have hBM : Commute B M := hAM.cfcₙ_nnreal NNReal.sqrt
  have hBiM : Commute B⁻¹ M := by
    show B⁻¹ * M = M * B⁻¹
    calc B⁻¹ * M = B⁻¹ * (M * (B * B⁻¹)) := by rw [mul_inv_cancel_of_posDef hB, mul_one]
      _ = B⁻¹ * ((M * B) * B⁻¹) := by simp only [mul_assoc]
      _ = B⁻¹ * ((B * M) * B⁻¹) := by rw [← hBM.eq]
      _ = (B⁻¹ * B) * M * B⁻¹ := by simp only [mul_assoc]
      _ = M * B⁻¹ := by rw [inv_mul_cancel_of_posDef hB, one_mul]
  have hSB : Commute (B⁻¹ * M * B⁻¹) B := by
    show (B⁻¹ * M * B⁻¹) * B = B * (B⁻¹ * M * B⁻¹)
    calc (B⁻¹ * M * B⁻¹) * B = B⁻¹ * M * (B⁻¹ * B) := by simp only [mul_assoc]
      _ = B⁻¹ * M := by rw [inv_mul_cancel_of_posDef hB, mul_one]
      _ = (B * B⁻¹) * (B⁻¹ * M) := by rw [mul_inv_cancel_of_posDef hB, one_mul]
      _ = B * (B⁻¹ * (B⁻¹ * M)) := by simp only [mul_assoc]
      _ = B * (B⁻¹ * (M * B⁻¹)) := by rw [← hBiM.eq]
      _ = B * (B⁻¹ * M * B⁻¹) := by simp only [mul_assoc]
  set S := B⁻¹ * M * B⁻¹
  have hS : S.PosDef := posDef_conj_right hM hB.inv
  set R := CFC.sqrt S
  have hRB : Commute R B := hSB.cfcₙ_nnreal NNReal.sqrt
  have hRR : R * R = S :=
    CFC.sqrt_mul_sqrt_self S (Matrix.nonneg_iff_posSemidef.mpr hS.posSemidef)
  have hGG : G * G = A * M := by
    change (B * R * B) * (B * R * B) = A * M
    calc (B * R * B) * (B * R * B)
        = B * (R * B) * (B * R) * B := by simp only [mul_assoc]
      _ = B * (B * R) * (R * B) * B := by rw [hRB.eq]
      _ = B * B * (R * R) * B * B := by simp only [mul_assoc]
      _ = B * B * S * B * B := by rw [hRR]
      _ = B * (B * (B⁻¹ * M * B⁻¹) * B) * B := by
          rw [show S = B⁻¹ * M * B⁻¹ from rfl]; simp only [mul_assoc]
      _ = B * ((B * B⁻¹) * M * (B⁻¹ * B)) * B := by simp only [mul_assoc]
      _ = B * M * B := by
          rw [mul_inv_cancel_of_posDef hB, inv_mul_cancel_of_posDef hB, one_mul, mul_one]
      _ = (B * B) * M := by rw [mul_assoc, ← hBM.eq, ← mul_assoc]
      _ = A * M := by
          rw [CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.mpr hA.posSemidef)]
  refine ⟨hGG, fun v α μ hvA hvM => ?_⟩
  by_cases hv : v = 0
  · subst hv; simp
  have hpos_α : 0 < α := by
    have h1 : 0 < star v ⬝ᵥ (A *ᵥ v) := hA.dotProduct_mulVec_pos hv
    rw [hvA, dotProduct_smul, smul_eq_mul] at h1
    have hvv : 0 < star v ⬝ᵥ v := Matrix.dotProduct_star_self_pos_iff.mpr hv
    exact (mul_pos_iff_of_pos_right hvv).mp h1
  have hpos_μ : 0 < μ := by
    have h1 : 0 < star v ⬝ᵥ (M *ᵥ v) := hM.dotProduct_mulVec_pos hv
    rw [hvM, dotProduct_smul, smul_eq_mul] at h1
    have hvv : 0 < star v ⬝ᵥ v := Matrix.dotProduct_star_self_pos_iff.mpr hv
    exact (mul_pos_iff_of_pos_right hvv).mp h1
  set s := Real.sqrt (α * μ)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = α * μ := Real.sq_sqrt (mul_pos hpos_α hpos_μ).le
  have hG_pd : G.PosDef := (posDef_geomMean_and_riccati hA hM).1
  have hGp : (G + s • (1 : Matrix n n ℝ)).PosDef :=
    hG_pd.add_posSemidef (PosSemidef.one.smul hs0)
  have hmul : (G + s • (1 : Matrix n n ℝ)) *ᵥ ((G - s • (1 : Matrix n n ℝ)) *ᵥ v) = 0 := by
    rw [mulVec_mulVec]
    have hmat : (G + s • (1 : Matrix n n ℝ)) * (G - s • (1 : Matrix n n ℝ)) =
        G * G - (s ^ 2) • (1 : Matrix n n ℝ) := by
      rw [add_mul, mul_sub, mul_sub, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
        smul_mul_assoc, one_mul, smul_smul, pow_two s]
      abel
    rw [hmat, sub_mulVec, smul_mulVec, one_mulVec, hGG]
    have hAMv : (A * M) *ᵥ v = (α * μ) • v := by
      rw [← mulVec_mulVec, hvM, mulVec_smul, hvA, smul_smul, mul_comm]
    rw [hAMv, ← hs2, sub_self]
  have hinj : Function.Injective ((G + s • (1 : Matrix n n ℝ)).mulVec) :=
    Matrix.mulVec_injective_of_isUnit hGp.isUnit
  have hzero : (G - s • (1 : Matrix n n ℝ)) *ᵥ v = 0 := hinj (by simpa using hmul)
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hzero
  exact hzero

private lemma part1 :
    ∀ (n : Type) [Fintype n] [DecidableEq n] (H M : Matrix n n ℝ),
      (-H).PosDef → M.PosDef →
      let A : Matrix n n ℝ := (-H)⁻¹
      let G : Matrix n n ℝ := OMA.S_mo_184412.geomMean A M
      G.PosDef ∧ G * A⁻¹ * G = M ∧
      (∀ X : Matrix n n ℝ, X.PosDef → X * A⁻¹ * X = M → X = G) ∧
      (∀ (v : n → ℝ) (lam : ℝ), v ≠ 0 → G *ᵥ v = lam • A *ᵥ v → 0 < lam) ∧
      (∀ (v : n → ℝ) (lam : ℝ), 0 ≤ lam →
        ((-H * G) *ᵥ v = lam • v ↔ (-H * M) *ᵥ v = (lam ^ 2) • v)) ∧
      (H * M = M * H →
        G * G = A * M ∧
        ∀ (v : n → ℝ) (α μ : ℝ), A *ᵥ v = α • v → M *ᵥ v = μ • v →
          G *ᵥ v = Real.sqrt (α * μ) • v) := by
  intro n _ _ H M hH hM A G
  have hA : A.PosDef := hH.inv
  have hAi : A⁻¹ = -H := inv_inv_of_posDef hH
  obtain ⟨hG_pd, hRic⟩ := posDef_geomMean_and_riccati hA hM
  refine ⟨hG_pd, hRic, fun X hX hXR => geomMean_unique hA hM hX hXR, ?_, ?_, ?_⟩
  · intro v lam hv hGv
    have h1 : 0 < star v ⬝ᵥ (G *ᵥ v) := hG_pd.dotProduct_mulVec_pos hv
    have h2 : 0 < star v ⬝ᵥ (A *ᵥ v) := hA.dotProduct_mulVec_pos hv
    rw [hGv, ← mulVec_smul, mulVec_smul, dotProduct_smul, smul_eq_mul] at h1
    exact (mul_pos_iff_of_pos_right h2).mp h1
  · intro v lam hlam
    set B := CFC.sqrt A
    have hB : B.PosDef := posDef_sqrt hA
    have hBi : B⁻¹.PosDef := hB.inv
    have hS : (B⁻¹ * M * B⁻¹).PosDef := posDef_conj_right hM hBi
    set R := CFC.sqrt (B⁻¹ * M * B⁻¹)
    have hR : R.PosDef := posDef_sqrt hS
    have hRR : R * R = B⁻¹ * M * B⁻¹ :=
      CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr hS.posSemidef)
    have hBB : B * B = A := CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.mpr hA.posSemidef)
    have hBi_sq : B⁻¹ * B⁻¹ = A⁻¹ := by rw [← hBB, Matrix.mul_inv_rev]
    have h_lhs : (-H * G) *ᵥ v = lam • v ↔ R *ᵥ (B *ᵥ v) = lam • (B *ᵥ v) := by
      have hG_def : G = B * R * B := rfl
      have hHG : -H * G = B⁻¹ * R * B := by
        rw [← hAi, ← hBi_sq, hG_def]
        calc (B⁻¹ * B⁻¹) * (B * R * B) = B⁻¹ * (B⁻¹ * B) * R * B := by simp only [mul_assoc]
          _ = B⁻¹ * R * B := by rw [inv_mul_cancel_of_posDef hB, mul_one]
      rw [hHG]
      have hinj : Function.Injective (B⁻¹.mulVec) := Matrix.mulVec_injective_of_isUnit hBi.isUnit
      constructor
      · intro h
        apply hinj
        have h1 : B⁻¹ *ᵥ (R *ᵥ (B *ᵥ v)) = (B⁻¹ * R * B) *ᵥ v := by
          rw [mulVec_mulVec, mulVec_mulVec]
        have h2 : B⁻¹ *ᵥ (lam • (B *ᵥ v)) = lam • v := by
          rw [mulVec_smul, mulVec_mulVec, inv_mul_cancel_of_posDef hB, one_mulVec]
        rw [h1, h2, h]
      · intro h
        calc (B⁻¹ * R * B) *ᵥ v = B⁻¹ *ᵥ (R *ᵥ (B *ᵥ v)) := by
              simp only [← mulVec_mulVec]
          _ = B⁻¹ *ᵥ (lam • (B *ᵥ v)) := by rw [h]
          _ = lam • ((B⁻¹ * B) *ᵥ v) := by rw [mulVec_smul, mulVec_mulVec]
          _ = lam • v := by rw [inv_mul_cancel_of_posDef hB, one_mulVec]
    have h_rhs : (-H * M) *ᵥ v = (lam ^ 2) • v ↔
        (B⁻¹ * M * B⁻¹) *ᵥ (B *ᵥ v) = (lam ^ 2) • (B *ᵥ v) := by
      have hHM_eq : -H * M = B⁻¹ * (B⁻¹ * M * B⁻¹) * B := by
        rw [← hAi, ← hBi_sq]
        calc (B⁻¹ * B⁻¹) * M = (B⁻¹ * (B⁻¹ * M)) * (B⁻¹ * B) := by
              rw [inv_mul_cancel_of_posDef hB, mul_one, mul_assoc]
          _ = B⁻¹ * (B⁻¹ * M * B⁻¹) * B := by simp only [mul_assoc]
      rw [hHM_eq]
      have hinj : Function.Injective (B⁻¹.mulVec) := Matrix.mulVec_injective_of_isUnit hBi.isUnit
      constructor
      · intro h
        apply hinj
        have h1 : B⁻¹ *ᵥ ((B⁻¹ * M * B⁻¹) *ᵥ (B *ᵥ v)) = (B⁻¹ * (B⁻¹ * M * B⁻¹) * B) *ᵥ v := by
          rw [mulVec_mulVec, mulVec_mulVec]
        have h2 : B⁻¹ *ᵥ ((lam ^ 2) • (B *ᵥ v)) = (lam ^ 2) • v := by
          rw [mulVec_smul, mulVec_mulVec, inv_mul_cancel_of_posDef hB, one_mulVec]
        rw [h1, h2, h]
      · intro h
        calc (B⁻¹ * (B⁻¹ * M * B⁻¹) * B) *ᵥ v
            = B⁻¹ *ᵥ ((B⁻¹ * M * B⁻¹) *ᵥ (B *ᵥ v)) := by
              simp only [← mulVec_mulVec]
          _ = B⁻¹ *ᵥ ((lam ^ 2) • (B *ᵥ v)) := by rw [h]
          _ = (lam ^ 2) • ((B⁻¹ * B) *ᵥ v) := by rw [mulVec_smul, mulVec_mulVec]
          _ = (lam ^ 2) • v := by rw [inv_mul_cancel_of_posDef hB, one_mulVec]
    rw [h_lhs, h_rhs]
    set w := B *ᵥ v
    constructor
    · intro hRw
      calc (B⁻¹ * M * B⁻¹) *ᵥ w = (R * R) *ᵥ w := by rw [hRR]
        _ = R *ᵥ (R *ᵥ w) := by rw [← mulVec_mulVec]
        _ = R *ᵥ (lam • w) := by rw [hRw]
        _ = lam • (R *ᵥ w) := by rw [mulVec_smul]
        _ = lam • (lam • w) := by rw [hRw]
        _ = (lam ^ 2) • w := by rw [smul_smul, ← pow_two]
    · intro hSw
      have hRp : (R + lam • (1 : Matrix n n ℝ)).PosDef :=
        hR.add_posSemidef (PosSemidef.one.smul hlam)
      have hmul : (R + lam • (1 : Matrix n n ℝ)) *ᵥ ((R - lam • (1 : Matrix n n ℝ)) *ᵥ w) = 0 := by
        rw [mulVec_mulVec]
        have hmat : (R + lam • (1 : Matrix n n ℝ)) * (R - lam • (1 : Matrix n n ℝ)) =
            R * R - (lam ^ 2) • (1 : Matrix n n ℝ) := by
          rw [add_mul, mul_sub, mul_sub, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
            smul_mul_assoc, one_mul, smul_smul, pow_two lam]
          abel
        rw [hmat, sub_mulVec, smul_mulVec, one_mulVec, hRR, hSw, sub_self]
      have hinj : Function.Injective ((R + lam • (1 : Matrix n n ℝ)).mulVec) :=
        Matrix.mulVec_injective_of_isUnit hRp.isUnit
      have hzero : (R - lam • (1 : Matrix n n ℝ)) *ᵥ w = 0 := hinj (by simpa using hmul)
      rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hzero
      exact hzero
  · exact fun hHM => commute_geomMean_parts hH hM hHM

private lemma cayley_hamilton_fin2_det1 (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det = 1) :
    B * B + 1 = B.trace • B := by
  ext i j
  have hdet : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hB
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace] <;>
    nlinarith

private lemma det_one_add_fin2 (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det = 1) :
    (1 + B).det = 2 + B.trace := by
  have hdet : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hB
  simp [Matrix.det_fin_two, Matrix.trace]
  linarith

private lemma part2 :
    ∀ (H M : Matrix (Fin 2) (Fin 2) ℝ),
      (-H).PosDef → M.PosDef →
      let A : Matrix (Fin 2) (Fin 2) ℝ := (-H)⁻¹
      A.det = 1 → M.det = 1 →
      OMA.S_mo_184412.geomMean A M = (Real.sqrt (A + M).det)⁻¹ • (A + M) := by
  intro H M hH hM A hAdet hMdet
  have hA : A.PosDef := hH.inv
  have hAM : (A + M).PosDef := hA.add hM
  have hd_pos : 0 < (A + M).det := hAM.det_pos
  set d := (A + M).det
  set X := (Real.sqrt d)⁻¹ • (A + M)
  have hX_pd : X.PosDef := hAM.smul (inv_pos.mpr (Real.sqrt_pos.mpr hd_pos))
  set B := A⁻¹ * M
  have hB_det : B.det = 1 := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, hAdet, hMdet]
    norm_num
  have hCH := cayley_hamilton_fin2_det1 B hB_det
  have hdet_eq : d = 2 + B.trace := by
    have hfac : A + M = A * (1 + B) := by
      rw [mul_add, mul_one]
      change A + M = A + A * (A⁻¹ * M)
      rw [← mul_assoc, mul_inv_cancel_of_posDef hA, one_mul]
    rw [show d = (A + M).det from rfl, hfac, Matrix.det_mul, hAdet, one_mul,
      det_one_add_fin2 B hB_det]
  have hA_CH : M * A⁻¹ * M + A = B.trace • M := by
    have hmul := congrArg (fun Z => A * Z) hCH
    rw [mul_add, mul_one, Matrix.mul_smul] at hmul
    have hAB : A * B = M := by
      change A * (A⁻¹ * M) = M
      rw [← mul_assoc, mul_inv_cancel_of_posDef hA, one_mul]
    have hABB : A * (B * B) = M * A⁻¹ * M := by
      rw [← mul_assoc A B B, hAB]
      change M * (A⁻¹ * M) = M * A⁻¹ * M
      rw [mul_assoc]
    rwa [hABB, hAB] at hmul
  have hmid : (A + M) * A⁻¹ * (A + M) = d • M := by
    calc (A + M) * A⁻¹ * (A + M)
        = (A * A⁻¹ + M * A⁻¹) * (A + M) := by rw [add_mul]
      _ = (1 + M * A⁻¹) * (A + M) := by rw [mul_inv_cancel_of_posDef hA]
      _ = (A + M) + (M * A⁻¹ * A + M * A⁻¹ * M) := by rw [add_mul, one_mul, mul_add]
      _ = (A + M) + (M + M * A⁻¹ * M) := by
          rw [mul_assoc M A⁻¹ A, inv_mul_cancel_of_posDef hA, mul_one]
      _ = (M * A⁻¹ * M + A) + (M + M) := by abel
      _ = B.trace • M + ((2 : ℝ) • M) := by
          rw [hA_CH, two_smul]
      _ = (2 + B.trace) • M := by
          rw [← add_smul, add_comm B.trace 2]
      _ = d • M := by rw [← hdet_eq]
  have hRic : X * A⁻¹ * X = M := by
    change ((Real.sqrt d)⁻¹ • (A + M)) * A⁻¹ * ((Real.sqrt d)⁻¹ • (A + M)) = M
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hmid, smul_smul]
    have hsq : (Real.sqrt d)⁻¹ * (Real.sqrt d)⁻¹ * d = 1 := by
      calc (Real.sqrt d)⁻¹ * (Real.sqrt d)⁻¹ * d
          = (Real.sqrt d ^ 2)⁻¹ * d := by rw [pow_two, mul_inv]
        _ = d⁻¹ * d := by rw [Real.sq_sqrt hd_pos.le]
        _ = 1 := inv_mul_cancel₀ hd_pos.ne'
    rw [hsq, one_smul]
  exact ((part1 (Fin 2) H M hH hM).2.2.1 X hX_pd hRic).symm

private lemma part3 :
    ∃ (H M : Matrix (Fin 2) (Fin 2) ℝ),
      (-H).PosDef ∧ M.PosDef ∧
      ∀ (v : Fin 2 → ℝ) (lam μ : ℝ), v ≠ 0 →
        OMA.S_mo_184412.geomMean (-H)⁻¹ M *ᵥ v = lam • v → H *ᵥ v ≠ μ • v := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := -(Matrix.diagonal ![1, (1 / 4 : ℝ)])
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![1, 2]]
  have hH : (-H).PosDef := by
    change (-(-(Matrix.diagonal ![1, (1 / 4 : ℝ)]))).PosDef
    rw [neg_neg, Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hM : M.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [M]
    · intro x hx
      have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h
        rw [not_or, not_ne_iff, not_ne_iff] at h
        apply hx
        ext i
        fin_cases i <;> simp [h]
      have hquad : star x ⬝ᵥ (M *ᵥ x) =
          (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, M]
        ring
      rw [hquad]
      rcases hne with h0 | h1 <;> positivity
  refine ⟨H, M, hH, hM, ?_⟩
  intro v lam μ hv hGv hHv
  have h01 : v 0 = 0 ∨ v 1 = 0 := by
    have c0 := congrFun hHv 0
    have c1 := congrFun hHv 1
    simp [H, Matrix.mulVec] at c0 c1
    by_contra h
    rw [not_or] at h
    have hmu0 : μ = -1 := by
      have : (μ + 1) * v 0 = 0 := by linarith
      rcases mul_eq_zero.mp this with hm | hv0
      · linarith
      · exact False.elim (h.1 hv0)
    have hmu1 : μ = -(1 / 4 : ℝ) := by
      have : (μ + 1 / 4) * v 1 = 0 := by linarith
      rcases mul_eq_zero.mp this with hm | hv1
      · linarith
      · exact False.elim (h.2 hv1)
    linarith
  set G := OMA.S_mo_184412.geomMean (-H)⁻¹ M
  have h1 := part1 (Fin 2) H M hH hM
  have hG_pd : G.PosDef := h1.1
  have hRic : G * (-H)⁻¹⁻¹ * G = M := h1.2.1
  have hRic' : G * (-H) * G = M := by
    rwa [inv_inv_of_posDef hH] at hRic
  have hG01 : G 0 1 = 0 ∧ G 1 0 = 0 := by
    have hsym : G 1 0 = G 0 1 := by
      have hh := congrArg (fun Z : Matrix (Fin 2) (Fin 2) ℝ => Z 1 0) hG_pd.isHermitian.eq
      simpa using hh.symm
    rcases h01 with hv0 | hv1
    · have hv1 : v 1 ≠ 0 := by
        intro h
        apply hv
        ext i
        fin_cases i <;> simp [hv0, h]
      have cg := congrFun hGv 0
      simp [Matrix.mulVec, hv0] at cg
      have hg01 : G 0 1 = 0 := cg.resolve_right hv1
      exact ⟨hg01, by rw [hsym, hg01]⟩
    · have hv0 : v 0 ≠ 0 := by
        intro h
        apply hv
        ext i
        fin_cases i <;> simp [hv1, h]
      have cg := congrFun hGv 1
      simp [Matrix.mulVec, hv1] at cg
      have hg10 : G 1 0 = 0 := cg.resolve_right hv0
      exact ⟨by rw [← hsym, hg10], hg10⟩
  have hM01 : (G * (-H) * G) 0 1 = 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, H, hG01.1]
  have hM01' : M 0 1 = 1 := by simp [M]
  have h_eq := congrArg (fun Z : Matrix (Fin 2) (Fin 2) ℝ => Z 0 1) hRic'
  linarith

end OMA.P_mo_184412

theorem OMA.solution : type_of% @OMA.S_mo_184412.main :=
  ⟨OMA.P_mo_184412.part1, OMA.P_mo_184412.part2, OMA.P_mo_184412.part3⟩
