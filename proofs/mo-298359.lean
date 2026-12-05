import OMAStatements.S_mo_298359

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator NNReal

namespace OMA.S_mo_298359

/-- Multiplication by a complex scalar on the real plane with basis \(1,i\). -/
private noncomputable def complexBlock : ℂ →⋆ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun z := !![z.re, -z.im; z.im, z.re]
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_one' := by simp [Matrix.one_fin_two]
  map_mul' z w := by
    rw [Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Complex.mul_re, Complex.mul_im] <;> ring
  map_add' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [add_comm]
  commutes' t := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_matrix_apply]
  map_star' z := by
    rw [Matrix.star_eq_conjTranspose, Complex.star_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

private lemma complexBlock_injective : Function.Injective complexBlock := by
  intro z w h
  apply Complex.ext
  · exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  · exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) h

/-- Replace each complex entry by its real block, then enumerate the resulting indices. -/
private noncomputable def realify (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →⋆ₐ[ℝ] Matrix (Fin (n * 2)) (Fin (n * 2)) ℝ where
  __ := (Matrix.reindexAlgEquiv ℝ ℝ finProdFinEquiv).toAlgHom.comp
    ((Matrix.compAlgEquiv (Fin n) (Fin 2) ℝ ℝ).toAlgHom.comp complexBlock.toAlgHom.mapMatrix)
  map_star' M := by
    ext i j
    let r : Fin n × Fin 2 := finProdFinEquiv.symm i
    let s : Fin n × Fin 2 := finProdFinEquiv.symm j
    change complexBlock (star (M s.1 r.1)) r.2 s.2 =
      star (complexBlock (M s.1 r.1) s.2 r.2)
    rw [map_star]
    rfl

private lemma realify_injective (n : ℕ) : Function.Injective (realify n) := by
  exact (Matrix.reindexAlgEquiv ℝ ℝ finProdFinEquiv).injective.comp
    ((Matrix.compAlgEquiv (Fin n) (Fin 2) ℝ ℝ).injective.comp
      (Matrix.map_injective complexBlock_injective))

/-- Regard a real matrix as a complex matrix, entry by entry. -/
private noncomputable def complexify (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →⋆ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ where
  __ := (RCLike.ofRealStarAlgHom ℂ).toAlgHom.mapMatrix
  map_star' M := by
    ext i j
    change (RCLike.ofRealStarAlgHom ℂ) (star (M j i)) =
      star ((RCLike.ofRealStarAlgHom ℂ) (M j i))
    exact map_star _ _

private lemma complexify_injective (n : ℕ) : Function.Injective (complexify n) :=
  Matrix.map_injective Complex.ofReal_injective

section Transfer

variable {K L : Type} [RCLike K] [RCLike L] {n m : ℕ}
variable (φ : Matrix (Fin n) (Fin n) K →⋆ₐ[ℝ] Matrix (Fin m) (Fin m) L)

/-- Finite spectra permit arbitrary scalar functions in functoriality of the calculus. -/
private lemma map_matrix_cfc (g : ℝ → ℝ) {A : Matrix (Fin n) (Fin n) K}
    (hA : IsSelfAdjoint A) :
    φ (cfc g A) = cfc g (φ A) :=
  φ.map_cfc g A (A.finite_real_spectrum.continuousOn g)
    φ.toAlgHom.toLinearMap.continuous_of_finiteDimensional hA (hA.map φ)

/-- The negative spectral part detects positive semidefiniteness of self-adjoint matrices. -/
private lemma map_nonneg_iff (hφ : Function.Injective φ)
    {A : Matrix (Fin n) (Fin n) K} (hA : IsSelfAdjoint A) :
    0 ≤ φ A ↔ 0 ≤ A := by
  rw [← CFC.negPart_eq_zero_iff _ (hA.map φ), ← CFC.negPart_eq_zero_iff A hA]
  rw [CFC.negPart_def, CFC.negPart_def, cfcₙ_eq_cfc, cfcₙ_eq_cfc,
    ← map_matrix_cfc φ _ hA, ← map_zero φ]
  exact hφ.eq_iff

/-- An injective real star-algebra map transports comparisons in both directions. -/
private lemma map_le_iff (hφ : Function.Injective φ)
    {A B : Matrix (Fin n) (Fin n) K} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    φ A ≤ φ B ↔ A ≤ B :=
  calc
    φ A ≤ φ B ↔ 0 ≤ φ B - φ A := sub_nonneg.symm
    _ ↔ 0 ≤ φ (B - A) := by rw [map_sub]
    _ ↔ 0 ≤ B - A := map_nonneg_iff φ hφ (hB.sub hA)
    _ ↔ A ≤ B := sub_nonneg

/-- A test in the target size transfers back to the source size. -/
private lemma transfer (hφ : Function.Injective φ) {f : ℝ≥0 → ℝ}
    (hf : OperatorMonotone L f) (X Y : Matrix (Fin n) (Fin n) K)
    (hY : 0 ≤ Y) (hYX : Y ≤ X) :
    cfc (extendScalar f) Y ≤ cfc (extendScalar f) X := by
  have hYsa := IsSelfAdjoint.of_nonneg hY
  have hXsa := IsSelfAdjoint.of_nonneg (hY.trans hYX)
  have h := hf m (φ X) (φ Y) ((map_nonneg_iff φ hφ hYsa).mpr hY)
    ((map_le_iff φ hφ hYsa hXsa).mpr hYX)
  rw [← map_matrix_cfc φ _ hYsa, ← map_matrix_cfc φ _ hXsa] at h
  exact (map_le_iff φ hφ IsSelfAdjoint.cfc IsSelfAdjoint.cfc).mp h

end Transfer

end OMA.S_mo_298359

theorem OMA.solution : type_of% @OMA.S_mo_298359.main := by
  intro f
  constructor
  · intro hf n X Y hY hYX
    exact OMA.S_mo_298359.transfer _ (OMA.S_mo_298359.realify_injective n) hf X Y hY hYX
  · intro hf n X Y hY hYX
    exact OMA.S_mo_298359.transfer _ (OMA.S_mo_298359.complexify_injective n) hf X Y hY hYX
