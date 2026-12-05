import OMAStatements.S_mo_234519
import Mathlib

private def xFun : Fin 12 → Fin 12 :=
  ![9, 10, 3, 11, 4, 5, 6, 7, 0, 8, 1, 2]

private def yFun : Fin 12 → Fin 12 :=
  ![6, 4, 10, 2, 0, 8, 3, 11, 9, 1, 7, 5]

private def xInvFun : Fin 12 → Fin 12 :=
  ![8, 10, 11, 2, 4, 5, 6, 7, 9, 0, 1, 3]

private def yInvFun : Fin 12 → Fin 12 :=
  ![4, 9, 3, 6, 1, 11, 0, 10, 5, 8, 2, 7]

private def xPerm : Equiv.Perm (Fin 12) where
  toFun := xFun
  invFun := xInvFun
  left_inv := by decide
  right_inv := by decide

private def yPerm : Equiv.Perm (Fin 12) where
  toFun := yFun
  invFun := yInvFun
  left_inv := by decide
  right_inv := by decide

private def vVecZ : Fin 12 → ℤ :=
  ![2, 3, 4, -2, -1, -1, 1, 1, 2, -4, -3, -2]

private def vVec : Fin 12 → ℚ := fun i => (vVecZ i : ℚ)

private lemma vVecZ_ann : ∀ i : Fin 12, 5 * vVecZ (xPerm i) + 6 * vVecZ (yPerm i) + 7 * vVecZ i = 0 := by
  decide

private lemma vVec_ann : ∀ i : Fin 12, 5 * vVec (xPerm i) + 6 * vVec (yPerm i) + 7 * vVec i = 0 := by
  intro i
  have h := vVecZ_ann i
  dsimp only [vVec]
  exact_mod_cast h

private def permMat (p : Equiv.Perm (Fin 12)) : Matrix (Fin 12) (Fin 12) ℚ :=
  fun i j => if i = p j then 1 else 0

private lemma permMat_one : permMat 1 = (1 : Matrix (Fin 12) (Fin 12) ℚ) := by
  ext i j
  by_cases h : i = j <;> simp [permMat, Matrix.one_apply, h]

private lemma permMat_mul (p q : Equiv.Perm (Fin 12)) :
    permMat (p * q) = permMat p * permMat q := by
  ext i k
  by_cases h : i = p (q k) <;> simp [permMat, Matrix.mul_apply, Equiv.Perm.mul_apply, h]

private lemma vecMul_permMat (v : Fin 12 → ℚ) (p : Equiv.Perm (Fin 12)) (j : Fin 12) :
    Matrix.vecMul v (permMat p) j = v (p j) := by
  simp [Matrix.vecMul, dotProduct, permMat]

theorem OMA.solution : type_of% @OMA.S_mo_234519.main := by
  let G : Subgroup (Equiv.Perm (Fin 12)) :=
    Subgroup.closure ({xPerm, yPerm} : Set (Equiv.Perm (Fin 12)))
  let gx : G := ⟨xPerm, Subgroup.subset_closure (by simp)⟩
  let gy : G := ⟨yPerm, Subgroup.subset_closure (by simp)⟩
  let f : FreeGroup Bool →* G := FreeGroup.lift (fun b => if b then gx else gy)
  refine ⟨G, inferInstance, inferInstance, f, ?_, ?_⟩
  · intro g
    have hmem : (g : Equiv.Perm (Fin 12)) ∈ Subgroup.map G.subtype f.range := by
      have hle : G ≤ Subgroup.map G.subtype f.range := by
        rw [Subgroup.closure_le]
        intro p hp
        rcases hp with rfl | rfl
        · exact ⟨gx, ⟨FreeGroup.of true, by simp [f]⟩, rfl⟩
        · exact ⟨gy, ⟨FreeGroup.of false, by simp [f]⟩, rfl⟩
      exact hle g.2
    rcases hmem with ⟨g', ⟨w, hw⟩, hEq⟩
    refine ⟨w, ?_⟩
    rw [hw]
    exact Subtype.ext hEq
  · rintro ⟨h, hh⟩
    let ρ : G →* Matrix (Fin 12) (Fin 12) ℚ :=
      { toFun := fun g => permMat g.1
        map_one' := permMat_one
        map_mul' := fun g₁ g₂ => permMat_mul g₁.1 g₂.1 }
    let Φ : MonoidAlgebra ℚ G →ₐ[ℚ] Matrix (Fin 12) (Fin 12) ℚ :=
      MonoidAlgebra.lift ℚ (Matrix (Fin 12) (Fin 12) ℚ) G ρ
    let s : MonoidAlgebra ℚ G :=
      MonoidAlgebra.single (f (FreeGroup.of true)) 5 +
      MonoidAlgebra.single (f (FreeGroup.of false)) 6 +
      MonoidAlgebra.single 1 7
    have hΦs : Matrix.vecMul vVec (Φ s) = 0 := by
      funext j
      have hfx : (f (FreeGroup.of true)).1 = xPerm := by simp [f, gx]
      have hfy : (f (FreeGroup.of false)).1 = yPerm := by simp [f, gy]
      have hEval : Φ s = (5 : ℚ) • permMat xPerm + (6 : ℚ) • permMat yPerm +
          (7 : ℚ) • (1 : Matrix (Fin 12) (Fin 12) ℚ) := by
        dsimp only [s, Φ]
        simp only [map_add, MonoidAlgebra.lift_single, ρ, MonoidHom.coe_mk, OneHom.coe_mk,
          hfx, hfy, OneMemClass.coe_one, permMat_one]
      rw [hEval]
      simp only [Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_one, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vecMul_permMat]
      exact vVec_ann j
    have hmul : Φ s * Φ h = 1 := by
      rw [← map_mul, hh, map_one]
    have hzero : vVec = 0 := by
      calc vVec = Matrix.vecMul vVec 1 := (Matrix.vecMul_one vVec).symm
        _ = Matrix.vecMul vVec (Φ s * Φ h) := by rw [hmul]
        _ = Matrix.vecMul (Matrix.vecMul vVec (Φ s)) (Φ h) := (Matrix.vecMul_vecMul vVec (Φ s) (Φ h)).symm
        _ = Matrix.vecMul 0 (Φ h) := by rw [hΦs]
        _ = 0 := Matrix.zero_vecMul (Φ h)
    have h0 := congrFun hzero 0
    norm_num [vVec, vVecZ] at h0
