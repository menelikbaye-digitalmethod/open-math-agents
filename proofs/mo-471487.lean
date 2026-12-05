import OMAStatements.S_mo_471487

open scoped BigOperators
open Matrix

namespace OMA.S_mo_471487

open scoped MatrixOrder in
private theorem gram {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) :
    ∃ B, P = Bᴴ * B := by
  obtain ⟨B, hB⟩ := (CStarAlgebra.nonneg_iff_eq_star_mul_self).mp hP.nonneg
  exact ⟨B, hB⟩

private theorem top_posDef {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef) :
    (B * X * Bᴴ + 1).PosDef :=
  Matrix.PosDef.one.posSemidef_add (hX.mul_mul_conjTranspose_same B)

private theorem denominator_unit {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef) :
    IsUnit (Bᴴ * B * X + 1) := by
  have hM := (isUnit_iff_isUnit_det _).mp (top_posDef B hX).isUnit
  rw [Matrix.mul_assoc, isUnit_iff_isUnit_det, det_mul_add_one_comm]
  exact hM

private theorem woodbury {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef) :
    X * (Bᴴ * B * X + 1)⁻¹ = X - X * Bᴴ * (B * X * Bᴴ + 1)⁻¹ * B * X := by
  let M := B * X * Bᴴ + 1
  let Y := Bᴴ * B * X + 1
  have hm : IsUnit M.det := (isUnit_iff_isUnit_det _).mp (top_posDef B hX).isUnit
  have hy : IsUnit Y.det := (isUnit_iff_isUnit_det _).mp (denominator_unit B hX)
  have hpush : B * X * Y = M * (B * X) := by dsimp [Y, M]; noncomm_ring
  have hcalc : (X - X * Bᴴ * M⁻¹ * B * X) * Y = X := by
    calc
      _ = X * Y - X * Bᴴ * (M⁻¹ * (B * X * Y)) := by noncomm_ring
      _ = X * Y - X * Bᴴ * (B * X) := by
        rw [hpush, Matrix.nonsing_inv_mul_cancel_left _ _ hm]
      _ = X := by dsimp [Y]; noncomm_ring
  calc
    _ = ((X - X * Bᴴ * M⁻¹ * B * X) * Y) * Y⁻¹ := by rw [hcalc]
    _ = _ := Matrix.mul_nonsing_inv_cancel_right _ _ hy

private theorem hypograph {n : ℕ} (z : Matrix (Fin n) Unit ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosSemidef) (t : ℝ) :
    (constraint z B X t).PosSemidef ↔ t ≤ term z (Bᴴ * B) X := by
  let M := B * X * Bᴴ + 1
  have hM : M.PosDef := top_posDef B hX
  let : Invertible M := hM.isUnit.invertible
  unfold constraint
  change (fromBlocks M (B * X * z) (B * X * z)ᴴ
    (zᴴ * X * z - diagonal (fun _ : Unit => t))).PosSemidef ↔ _
  rw [PosDef.fromBlocks₁₁ _ _ hM]
  have hsym : Xᴴ = X := hX.isHermitian
  have heq : zᴴ * X * z - diagonal (fun _ : Unit => t) - (B * X * z)ᴴ * M⁻¹ * (B * X * z) =
      zᴴ * (X * (Bᴴ * B * X + 1)⁻¹) * z - diagonal (fun _ : Unit => t) := by
    rw [woodbury B hX, conjTranspose_mul, conjTranspose_mul, hsym,
      Matrix.mul_sub, Matrix.sub_mul]
    change _ = zᴴ * X * z - zᴴ * (X * Bᴴ * M⁻¹ * B * X) * z - _
    simp only [Matrix.mul_assoc]
    abel
  rw [heq]
  have hscalar : zᴴ * (X * (Bᴴ * B * X + 1)⁻¹) * z - diagonal (fun _ : Unit => t) =
      diagonal (fun _ : Unit => term z (Bᴴ * B) X - t) := by
    ext i j
    cases i
    cases j
    simp [term]
  rw [hscalar, posSemidef_diagonal_iff]
  simp only [sub_nonneg, forall_const]

end OMA.S_mo_471487

open OMA.S_mo_471487

theorem OMA.solution : type_of% @OMA.S_mo_471487.main := by
  classical
  intro n N z P hP
  choose B hB using fun i => gram (hP i)
  have hUnit X (hX : Matrix.PosSemidef X) i : IsUnit (P i * X + 1) := by
    rw [hB i]
    exact denominator_unit (B i) hX
  have hTerm X (hX : Matrix.PosSemidef X) i t :
      (constraint z (B i) X t).PosSemidef ↔ t ≤ term z (P i) X := by
    rw [hB i]
    exact hypograph z (B i) hX t
  refine ⟨B, hB, hUnit, ?_, ?_, ?_⟩
  · intro X t hX
    exact forall_congr' fun i => hTerm X hX i (t i)
  · intro X hX v
    constructor
    · rintro ⟨t, ht, hv⟩
      exact hv.trans (Finset.sum_le_sum fun i _ => (hTerm X hX.1 i (t i)).mp (ht i))
    · intro hv
      exact ⟨fun i => term z (P i) X, fun i => (hTerm X hX.1 i _).mpr le_rfl, hv⟩
  · intro X
    constructor
    · rintro ⟨hX, hmax⟩
      refine ⟨fun i => term z (P i) X, hX, fun i => (hTerm X hX.1 i _).mpr le_rfl, ?_⟩
      intro Y s hY hs
      exact (Finset.sum_le_sum fun i _ => (hTerm Y hY.1 i (s i)).mp (hs i)).trans (hmax Y hY)
    · rintro ⟨t, hX, ht, hmax⟩
      refine ⟨hX, fun Y hY => ?_⟩
      exact (hmax Y (fun i => term z (P i) Y) hY
        (fun i => (hTerm Y hY.1 i _).mpr le_rfl)).trans
        (Finset.sum_le_sum fun i _ => (hTerm X hX.1 i (t i)).mp (ht i))
