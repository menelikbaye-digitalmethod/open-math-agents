import OMAStatements.S_mo_464727

namespace OMA.S_mo_464727
open Matrix Complex
open scoped MatrixOrder ComplexOrder Norms.L2Operator ComplexStarModule InnerProductSpace

private theorem hs_apply {n : ℕ} (A : M n →ₚ[ℂ] M n) (X : M n) :
    hsOp A (coords n X) = coords n (A X) := by simp [hsOp, LinearEquiv.conj_apply]

private theorem hsInner {n : ℕ} (X Y : M n) :
    inner ℂ (coords n X) (coords n Y) = (Xᴴ * Y).trace := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  exact Matrix.star_vec_dotProduct_vec X Y

private theorem innerPos {n : ℕ} {X Y : M n} (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    0 ≤ (inner ℂ (coords n X) (coords n Y)).re := by
  rw [hsInner, hx.posSemidef.isHermitian.eq]
  obtain ⟨u, hu⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
  rw [hu, Matrix.star_eq_conjTranspose, Matrix.trace_mul_cycle, Matrix.trace_mul_cycle Y]
  exact (RCLike.nonneg_iff.mp (hy.posSemidef.mul_mul_conjTranspose_same u).trace_nonneg).1

private theorem extremalSum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (B : E →L[ℂ] E) (u v : E) (r : ℝ)
    (hr : r = ‖B‖ ∨ r = -‖B‖) (ho : inner ℂ u v = 0)
    (he : B (u-v) = (r:ℂ) • (u-v))
    (hu : 0 ≤ (inner ℂ u (B u)).re) (hv : 0 ≤ (inner ℂ v (B v)).re)
    (huv : 0 ≤ (inner ℂ u (B v)).re) (hvu : 0 ≤ (inner ℂ v (B u)).re) :
    B (u+v) = (‖B‖:ℂ) • (u+v) := by
  have hn : ‖u-v‖^2 = ‖u+v‖^2 := by rw [@norm_sub_sq ℂ, @norm_add_sq ℂ, ho]; simp
  have h1 : (inner ℂ (u-v) (B (u-v))).re = r * ‖u-v‖^2 := by
    rw [he, inner_smul_right]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact congrArg (r * ·) (norm_sq_eq_re_inner (𝕜 := ℂ) (u-v)).symm
  rw [hn, map_sub, inner_sub_left, inner_sub_right, inner_sub_right] at h1
  simp only [Complex.sub_re] at h1
  have h2 : ‖B‖*‖u+v‖^2 ≤ (inner ℂ (u+v) (B (u+v))).re := by
    rw [map_add, inner_add_left, inner_add_right, inner_add_right]
    simp only [Complex.add_re]
    rcases hr with h|h <;> rw [h] at h1 <;> linarith
  have h3 := B.le_opNorm (u+v)
  have h4 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg B) (norm_nonneg (u+v)))).mpr h3
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have h5 := @norm_sub_sq ℂ _ _ _ _ (B (u+v)) ((‖B‖:ℂ) • (u+v))
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_norm, inner_smul_right,
    ← inner_conj_symm (𝕜 := ℂ) (B (u+v)) (u+v)] at h5
  simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.conj_re] at h5
  nlinarith [mul_le_mul_of_nonneg_left h2 (norm_nonneg B)]

private theorem posEigen {n : ℕ} (A : M n →ₚ[ℂ] M n) {X : M n}
    (hx : IsSelfAdjoint X) (r : ℝ) (hr : r = ‖hsOp A‖ ∨ r = -‖hsOp A‖)
    (he : A X = (r:ℂ) • X) :
    A (X⁺ + X⁻) = (‖hsOp A‖:ℂ) • (X⁺ + X⁻) := by
  let U := X⁺
  let V := X⁻
  have hU : 0 ≤ U := CFC.posPart_nonneg X
  have hV : 0 ≤ V := CFC.negPart_nonneg X
  have hsub : U - V = X := CFC.posPart_sub_negPart X hx
  have ho : inner ℂ (coords n U) (coords n V) = 0 := by
    rw [hsInner, hU.posSemidef.isHermitian.eq, CFC.posPart_mul_negPart, Matrix.trace_zero]
  have he' : hsOp A (coords n U - coords n V) = (r:ℂ) • (coords n U - coords n V) := by
    rw [← map_sub, hsub, hs_apply, he, map_smul]
  have hUV (P Q : M n) (hp : 0 ≤ P) (hq : 0 ≤ Q) :
      0 ≤ (inner ℂ (coords n P) (hsOp A (coords n Q))).re := by
    rw [hs_apply]; exact innerPos hp (A.map_nonneg hq)
  have h := extremalSum (hsOp A) _ _ r hr ho he' (hUV U U hU hU) (hUV V V hV hV)
    (hUV U V hU hV) (hUV V U hV hU)
  rwa [← map_add, hs_apply, ← map_smul, (coords n).injective.eq_iff] at h

end OMA.S_mo_464727
namespace OMA.S_mo_464727
open Matrix Complex
open scoped MatrixOrder ComplexOrder Norms.L2Operator ComplexStarModule InnerProductSpace

private theorem eigenParts {n : ℕ} (A : M n →ₚ[ℂ] M n) {Y : M n} {r : ℝ}
    (hY : A Y = (r:ℂ) • Y) :
    A (ℜ Y) = (r:ℂ) • (ℜ Y : M n) ∧ A (ℑ Y) = (r:ℂ) • (ℑ Y : M n) := by
  constructor
  · rw [map_realPart, hY, realPart_smul]; simp [Complex.coe_smul]
  · rw [map_imaginaryPart, hY, imaginaryPart_smul]; simp [Complex.coe_smul]

private theorem edge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] (B : E →L[ℂ] E) (hB : IsSelfAdjoint B) :
    ∃ (r : ℝ) (v : E), (r = ‖B‖ ∨ r = -‖B‖) ∧ v ≠ 0 ∧ B v = (r:ℂ) • v := by
  obtain ⟨r,hr,hmem⟩ : ∃ r : ℝ, (r = ‖B‖ ∨ r = -‖B‖) ∧ r ∈ spectrum ℝ B := by
    rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum hB with h|h
    · exact ⟨_,Or.inl rfl,h⟩
    · exact ⟨_,Or.inr rfl,h⟩
  have hC : (r:ℂ) ∈ spectrum ℂ B := spectrum.algebraMap_mem ℂ hmem
  let e := Module.End.toContinuousLinearMap (𝕜 := ℂ) E
  have hC' : (r:ℂ) ∈ spectrum ℂ (e.symm B) := by rw [AlgEquiv.spectrum_eq]; exact hC
  obtain ⟨v,hv,hv0⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hC').exists_hasEigenvector
  exact ⟨r,v,hr,hv0,Module.End.mem_eigenspace_iff.mp hv⟩

private theorem extremeHerm {n : ℕ} [NeZero n] (A : M n →ₚ[ℂ] M n) (hA : IsSelfAdjoint (hsOp A)) :
    ∃ (r : ℝ) (X : M n), (r = ‖hsOp A‖ ∨ r = -‖hsOp A‖) ∧
      IsSelfAdjoint X ∧ X ≠ 0 ∧ A X = (r:ℂ) • X := by
  obtain ⟨r,v,hr,hv0,hv⟩ := edge (hsOp A) hA
  obtain ⟨Y,rfl⟩ := (coords n).surjective v
  rw [hs_apply, ← map_smul] at hv
  have he := (coords n).injective hv
  have hY : Y ≠ 0 := fun h ↦ hv0 (by rw [h, map_zero])
  obtain ⟨hR,hI⟩ := eigenParts A he
  by_cases h : (ℜ Y : M n) = 0
  · refine ⟨r,ℑ Y,hr,(ℑ Y).2,?_,hI⟩
    intro hi
    exact hY (by rw [← realPart_add_I_smul_imaginaryPart Y, h, hi, smul_zero, add_zero])
  · exact ⟨r,ℜ Y,hr,(ℜ Y).2,h,hR⟩

end OMA.S_mo_464727

open OMA.S_mo_464727 Matrix Complex in
open scoped MatrixOrder ComplexOrder Norms.L2Operator ComplexStarModule in
theorem OMA.solution : type_of% @OMA.S_mo_464727.main := by
  intro n hn A hA irr
  let : NeZero n := ⟨hn.ne'⟩
  let s := ‖hsOp A‖
  have definite {Y : M n} (hy : 0 ≤ Y) (hne : Y ≠ 0) (he : A Y = (s:ℂ) • Y) :
      Y.PosDef := irr Y hy.posSemidef hne ⟨s,norm_nonneg _,he.le⟩
  obtain ⟨r,Z,hr,hZ,hne,he⟩ := extremeHerm A hA
  let X := Z⁺ + Z⁻
  have hp : 0 ≤ Z⁺ := CFC.posPart_nonneg _
  have hm : 0 ≤ Z⁻ := CFC.negPart_nonneg _
  have hX : X ≠ 0 := by
    intro hz
    have h1 : Z⁺ = 0 := le_antisymm ((show Z⁺ ≤ X from le_add_of_nonneg_right hm).trans_eq hz) hp
    have h2 : Z⁻ = 0 := le_antisymm ((show Z⁻ ≤ X from le_add_of_nonneg_left hp).trans_eq hz) hm
    exact hne (by rw [← CFC.posPart_sub_negPart Z hZ, h1, h2, sub_zero])
  have heX : A X = (s:ℂ) • X := posEigen A hZ r hr he
  have hdX := definite (add_nonneg hp hm) hX heX
  refine ⟨X,hX,hdX,heX,?_⟩
  have noHerm {Y : M n} (hy : IsSelfAdjoint Y) (ey : A Y = (s:ℂ) • Y) (ht : Y.trace = 0) : Y = 0 := by
    have hd := CFC.posPart_sub_negPart Y hy
    have ep := posEigen A hy s (Or.inl rfl) ey
    rw [map_add, smul_add] at ep
    rw [← hd, map_sub, smul_sub] at ey
    have eP : A Y⁺ = (s:ℂ) • Y⁺ := by
      change A Y⁺ + A Y⁻ = (s:ℂ) • Y⁺ + (s:ℂ) • Y⁻ at ep
      linear_combination (norm := module) (1/2:ℂ) • ep + (1/2:ℂ) • ey
    have hP : 0 ≤ Y⁺ := CFC.posPart_nonneg _
    have hQ : 0 ≤ Y⁻ := CFC.negPart_nonneg _
    have tt : Y⁺.trace = Y⁻.trace := sub_eq_zero.mp (by rw [← Matrix.trace_sub, hd, ht])
    have pz : Y⁺ = 0 := by
      by_contra h
      have hq : Y⁻ = 0 := (definite hP h eP).isUnit.mul_right_inj.mp
        (by rw [CFC.posPart_mul_negPart, mul_zero])
      exact h (hP.posSemidef.trace_eq_zero_iff.mp (by rw [tt,hq,Matrix.trace_zero]))
    have qz := hQ.posSemidef.trace_eq_zero_iff.mp (by rw [← tt,pz,Matrix.trace_zero])
    rw [← hd,pz,qz,sub_zero]
  intro Y ey
  let c := Y.trace / X.trace
  let W := Y - c • X
  have ew : A W = (s:ℂ) • W := by
    simp only [W,map_sub,map_smul,ey,heX,smul_sub]; rw [smul_comm c (s:ℂ)]
  have htX : X.trace ≠ 0 := fun h ↦ hX (hdX.posSemidef.trace_eq_zero_iff.mp h)
  have ht : W.trace = 0 := by simp [W,c,Matrix.trace_sub,Matrix.trace_smul,htX]
  let tr := Matrix.tracePositiveLinearMap (Fin n) ℂ ℂ
  have htr : tr W = 0 := ht
  obtain ⟨eR,eI⟩ := eigenParts A ew
  have hR : (ℜ W : M n) = 0 := noHerm (ℜ W).2 eR (by change tr (ℜ W) = 0; rw [map_realPart,htr]; simp)
  have hI : (ℑ W : M n) = 0 := noHerm (ℑ W).2 eI (by change tr (ℑ W) = 0; rw [map_imaginaryPart,htr]; simp)
  refine ⟨c, sub_eq_zero.mp ?_⟩
  change W = 0
  rw [← realPart_add_I_smul_imaginaryPart W,hR,hI,smul_zero,add_zero]
