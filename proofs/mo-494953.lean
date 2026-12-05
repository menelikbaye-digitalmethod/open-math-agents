import OMAStatements.S_mo_494953
import Mathlib
open OMA.S_mo_494953 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_494953.main := by
  intro k q _ _ F initial nonconj u v
  dsimp only
  let B : Vec k q →ₗ[ℝ] Vec k q := (F 1).comp (LinearMap.inr ℝ _ _)
  let M := LinearMap.toMatrix' B
  let w := M.det⁻¹ • M.adjugate.mulVec (v - F 1 (u,0))
  change M.det ≠ 0 ∧ F 0 (u,w) = u ∧ F 1 (u,w) = v ∧ _
  have inj : Function.Injective B := by
    apply (LinearMap.ker_eq_bot.mp _)
    exact LinearMap.ker_eq_bot'.mpr nonconj
  have bij := (LinearMap.injective_iff_surjective (f := B)).mp inj
  let e := LinearEquiv.ofBijective B ⟨inj,bij⟩
  have hd : M.det ≠ 0 := by
    rw [LinearMap.det_toMatrix' B]
    have hu := (LinearEquiv.isUnit_det e (Module.Basis.ofVectorSpace ℝ _) (Module.Basis.ofVectorSpace ℝ _)).ne_zero
    rw [LinearMap.det_toMatrix] at hu
    exact hu
  have split (a b : Vec k q) : F 1 (a,b) = F 1 (a,0) + B b := by
    change F 1 (a,b) = F 1 (a,0) + F 1 (0,b)
    rw [← map_add]
    simp
  have hw : B w = v - F 1 (u,0) := by
    rw [← LinearMap.toMatrix'_mulVec]
    change M.mulVec (M.det⁻¹ • M.adjugate.mulVec _) = _
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
      Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hd,
      one_smul]
  refine ⟨hd, initial _ _, by rw [split,hw]; abel, ?_⟩
  intro a b ha hb
  rw [initial] at ha
  subst a
  refine ⟨rfl, inj ?_⟩
  rw [split] at hb
  rw [hw, ← hb]
  abel
