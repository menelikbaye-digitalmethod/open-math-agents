import OMAStatements.S_mo_252765

open scoped ComplexOrder CStarAlgebra InnerProductSpace
open TensorProduct ContinuousLinearMap UniformSpace

namespace OMA.Mo252765

/-! ## Step 1: General CP and C*-matrix positivity helpers -/

private lemma cp_map_star {A₁ A₂ : Type*} [CStarAlgebra A₁] [CStarAlgebra A₂]
    [PartialOrder A₁] [StarOrderedRing A₁] [PartialOrder A₂] [StarOrderedRing A₂]
    (φ : A₁ →CP A₂) (a : A₁) : φ (star a) = star (φ a) := by
  obtain ⟨y, hy_nonneg, _, hy⟩ := CStarAlgebra.exists_sum_four_nonneg a
  have hys : ∀ i : Fin 4, star (y i) = y i := fun i =>
    (IsSelfAdjoint.of_nonneg (hy_nonneg i)).star_eq
  have hφys : ∀ i : Fin 4, star (φ (y i)) = φ (y i) := fun i =>
    (IsSelfAdjoint.of_nonneg (map_nonneg φ (hy_nonneg i))).star_eq
  conv_lhs => rw [hy]
  conv_rhs => rw [hy]
  simp only [star_sum, star_smul, map_sum, map_smul, hys, hφys]

private lemma starAlgEquiv_nonneg_iff {A₁ A₂ : Type*}
    [CStarAlgebra A₁] [PartialOrder A₁] [StarOrderedRing A₁]
    [CStarAlgebra A₂] [PartialOrder A₂] [StarOrderedRing A₂]
    (e : A₁ ≃⋆ₐ[ℂ] A₂) (x : A₁) : 0 ≤ x ↔ 0 ≤ e x := by
  constructor
  · intro hx
    have hsq : x = star (CFC.sqrt x) * CFC.sqrt x := by
      rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg x)).star_eq, CFC.sqrt_mul_sqrt_self x]
    have heq : e x = star (e (CFC.sqrt x)) * e (CFC.sqrt x) :=
      calc e x = e (star (CFC.sqrt x) * CFC.sqrt x) := by rw [← hsq]
        _ = e (star (CFC.sqrt x)) * e (CFC.sqrt x) := map_mul e _ _
        _ = star (e (CFC.sqrt x)) * e (CFC.sqrt x) := by rw [map_star]
    rw [heq]
    exact star_mul_self_nonneg _
  · intro hx
    have hsq : e x = star (CFC.sqrt (e x)) * CFC.sqrt (e x) := by
      rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (e x))).star_eq, CFC.sqrt_mul_sqrt_self (e x)]
    have hback : x = star (e.symm (CFC.sqrt (e x))) * e.symm (CFC.sqrt (e x)) := by
      apply e.injective
      calc e x = star (CFC.sqrt (e x)) * CFC.sqrt (e x) := hsq
        _ = star (e (e.symm (CFC.sqrt (e x)))) * e (e.symm (CFC.sqrt (e x))) := by
            rw [e.apply_symm_apply]
        _ = e (star (e.symm (CFC.sqrt (e x)))) * e (e.symm (CFC.sqrt (e x))) := by
            rw [map_star]
        _ = e (star (e.symm (CFC.sqrt (e x))) * e.symm (CFC.sqrt (e x))) :=
            (map_mul e _ _).symm
    rw [hback]
    exact star_mul_self_nonneg _

section BlockMatrix

private abbrev BlockSpace (k : ℕ) (K : Type) := PiLp 2 (fun _ : Fin k => K)

private noncomputable def blockProj {k : ℕ} {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (i : Fin k) : BlockSpace k K →L[ℂ] K :=
  (LinearMap.proj i : (∀ _ : Fin k, K) →ₗ[ℂ] K).comp
    (WithLp.linearEquiv 2 ℂ (∀ _ : Fin k, K)).toLinearMap |>.mkContinuous 1 fun x => by
      simpa [one_mul] using PiLp.norm_apply_le x i

private noncomputable def blockInj {k : ℕ} {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (j : Fin k) : K →L[ℂ] BlockSpace k K :=
  letI := Classical.decEq (Fin k)
  ({ toFun := fun v => WithLp.toLp 2 (Pi.single j v)
     map_add' := fun u v => by ext i; simp [Pi.single_apply]; split_ifs <;> simp
     map_smul' := fun c v => by ext i; simp [Pi.single_apply] } :
      K →ₗ[ℂ] BlockSpace k K).mkContinuous 1
    fun v => by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
      simp [apply_ite norm]

private lemma blockProj_apply {k : ℕ} {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (i : Fin k) (x : BlockSpace k K) :
    blockProj i x = x i := rfl

private lemma blockInj_apply {k : ℕ} {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (j : Fin k) (v : K) (i : Fin k) :
    (blockInj j v).ofLp i = if i = j then v else 0 := by
  classical
  simp [blockInj]

private noncomputable def blockCLM {k : ℕ} {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (M : CStarMatrix (Fin k) (Fin k) (K →L[ℂ] K)) :
    BlockSpace k K →L[ℂ] BlockSpace k K :=
  ({ toFun := fun x => WithLp.toLp 2 (fun i => ∑ j : Fin k, M i j (x j))
     map_add' := fun x y => by ext i; simp [map_add, Finset.sum_add_distrib]
     map_smul' := fun c x => by ext i; simp [map_smul, Finset.smul_sum] } :
      BlockSpace k K →ₗ[ℂ] BlockSpace k K).mkContinuous
    (√(∑ i : Fin k, (∑ j : Fin k, ‖M i j‖) ^ 2)) fun x => by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), PiLp.norm_sq_eq_of_L2]
      calc ∑ i : Fin k, ‖(WithLp.toLp 2 (fun i => ∑ j : Fin k, M i j (x j)) : BlockSpace k K) i‖ ^ 2
          ≤ ∑ i : Fin k, (∑ j : Fin k, ‖M i j‖) ^ 2 * ‖x‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hi : ‖∑ j : Fin k, M i j (x j)‖ ≤ (∑ j : Fin k, ‖M i j‖) * ‖x‖ := by
              calc ‖∑ j : Fin k, M i j (x j)‖
                  ≤ ∑ j : Fin k, ‖M i j (x j)‖ := norm_sum_le _ _
                _ ≤ ∑ j : Fin k, ‖M i j‖ * ‖x j‖ :=
                    Finset.sum_le_sum fun j _ => (M i j).le_opNorm (x j)
                _ ≤ ∑ j : Fin k, ‖M i j‖ * ‖x‖ :=
                    Finset.sum_le_sum fun j _ =>
                      mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg _)
                _ = (∑ j : Fin k, ‖M i j‖) * ‖x‖ := (Finset.sum_mul ..).symm
            calc ‖(WithLp.toLp 2 (fun i => ∑ j : Fin k, M i j (x j)) : BlockSpace k K) i‖ ^ 2
                = ‖∑ j : Fin k, M i j (x j)‖ ^ 2 := rfl
              _ ≤ ((∑ j : Fin k, ‖M i j‖) * ‖x‖) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) hi 2
              _ = (∑ j : Fin k, ‖M i j‖) ^ 2 * ‖x‖ ^ 2 := by ring
        _ = (∑ i : Fin k, (∑ j : Fin k, ‖M i j‖) ^ 2) * ‖x‖ ^ 2 := (Finset.sum_mul ..).symm

private lemma blockCLM_apply {k : ℕ} {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (M : CStarMatrix (Fin k) (Fin k) (K →L[ℂ] K))
    (x : BlockSpace k K) (i : Fin k) :
    (blockCLM M x).ofLp i = ∑ j : Fin k, M i j (x.ofLp j) := by
  simp [blockCLM]

private noncomputable def blockEquiv {k : ℕ} {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] :
    CStarMatrix (Fin k) (Fin k) (K →L[ℂ] K) ≃⋆ₐ[ℂ] (BlockSpace k K →L[ℂ] BlockSpace k K) where
  toFun := blockCLM
  invFun T := CStarMatrix.ofMatrix (Matrix.of fun i j => (blockProj i).comp (T.comp (blockInj j)))
  left_inv M := by
    ext i j v
    classical
    change ((blockProj i).comp ((blockCLM M).comp (blockInj j))) v = M i j v
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change (blockCLM M (blockInj j v)).ofLp i = M i j v
    rw [blockCLM_apply]
    simp only [blockInj_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro u _ hu; simp [hu]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  right_inv T := by
    ext x i
    classical
    have hx : x = ∑ j : Fin k, blockInj j (x.ofLp j) := by
      apply (WithLp.linearEquiv 2 ℂ (Fin k → K)).injective
      rw [map_sum]
      ext r
      simp [blockInj_apply]
    conv_rhs => rw [hx, map_sum]
    change (blockCLM (CStarMatrix.ofMatrix
        (Matrix.of fun i j => (blockProj i).comp (T.comp (blockInj j)))) x).ofLp i =
      ((WithLp.linearEquiv 2 ℂ (Fin k → K)) (∑ j : Fin k, T (blockInj j (x.ofLp j)))) i
    rw [blockCLM_apply, map_sum]
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [CStarMatrix.ofMatrix_apply, blockProj_apply]
  map_mul' M N := by
    ext x i
    change (blockCLM (M * N) x).ofLp i = (blockCLM M (blockCLM N x)).ofLp i
    simp only [blockCLM_apply, CStarMatrix.mul_apply, map_sum, sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun j _ => rfl
  map_add' M N := by
    ext x i
    change (blockCLM (M + N) x).ofLp i = (blockCLM M x + blockCLM N x).ofLp i
    rw [PiLp.add_apply, blockCLM_apply, blockCLM_apply, blockCLM_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => rfl
  map_smul' c M := by
    ext x i
    change (blockCLM (c • M) x).ofLp i = (c • blockCLM M x).ofLp i
    rw [PiLp.smul_apply, blockCLM_apply, blockCLM_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => rfl
  map_star' M := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine (ContinuousLinearMap.eq_adjoint_iff (blockCLM (star M)) (blockCLM M)).mpr fun x y => ?_
    simp only [PiLp.inner_apply, blockCLM_apply, inner_sum, sum_inner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change ⟪(star M j i) (x i), y j⟫_ℂ = ⟪x i, M i j (y j)⟫_ℂ
    rw [CStarMatrix.star_apply,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

private lemma cstarMatrix_clm_nonneg_iff {k : ℕ} {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (M : CStarMatrix (Fin k) (Fin k) (K →L[ℂ] K)) :
    0 ≤ M ↔ ∀ x : Fin k → K, 0 ≤ ∑ i : Fin k, ∑ j : Fin k, ⟪x i, M i j (x j)⟫_ℂ := by
  let e := blockEquiv (k := k) (K := K)
  rw [starAlgEquiv_nonneg_iff e M,
    ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  constructor
  · intro h x
    have hx := h (WithLp.toLp 2 x)
    have hinner : ⟪WithLp.toLp 2 x, e M (WithLp.toLp 2 x)⟫_ℂ =
        ∑ i : Fin k, ∑ j : Fin k, ⟪x i, M i j (x j)⟫_ℂ := by
      change ⟪WithLp.toLp 2 x, blockCLM M (WithLp.toLp 2 x)⟫_ℂ = _
      simp only [PiLp.inner_apply, blockCLM_apply, inner_sum]
    rw [← hinner, ← inner_conj_symm, Complex.nonneg_iff]
    constructor
    · rw [Complex.conj_re]
      exact hx.2
    · rw [Complex.conj_im]
      have him : (⟪e M (WithLp.toLp 2 x), WithLp.toLp 2 x⟫_ℂ).im = 0 := by
        simpa using (congrArg Complex.im hx.1).symm
      simp [him]
  · intro h y
    have hy := h (fun i => y i)
    have hinner : ⟪y, e M y⟫_ℂ =
        ∑ i : Fin k, ∑ j : Fin k, ⟪y i, M i j (y j)⟫_ℂ := by
      change ⟪y, blockCLM M y⟫_ℂ = _
      simp only [PiLp.inner_apply, blockCLM_apply, inner_sum]
    rw [← hinner, Complex.nonneg_iff] at hy
    have hconj : ⟪e M y, y⟫_ℂ = starRingEnd ℂ ⟪y, e M y⟫_ℂ := (inner_conj_symm _ _).symm
    have hre : (⟪e M y, y⟫_ℂ).re = (⟪y, e M y⟫_ℂ).re := by rw [hconj, Complex.conj_re]
    have him : (⟪e M y, y⟫_ℂ).im = -(⟪y, e M y⟫_ℂ).im := by rw [hconj, Complex.conj_im]
    constructor
    · apply Complex.ext
      · simp
      · simp [him, ← hy.2]
    · simp only [RCLike.re_to_complex, hre]
      exact hy.1

end BlockMatrix

/-! ## Step 2: Tensor sum representation and conjugation CP map -/

private lemma tensor_exists_fin_sum {A H : Type*} [AddCommMonoid A] [Module ℂ A]
    [AddCommMonoid H] [Module ℂ H] (x : A ⊗[ℂ] H) :
    ∃ (k : ℕ) (a : Fin k → A) (ξ : Fin k → H), x = ∑ i : Fin k, a i ⊗ₜ[ℂ] ξ i := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  | tmul a ξ => exact ⟨1, fun _ => a, fun _ => ξ, by simp⟩
  | add x y hx hy =>
    obtain ⟨k₁, a₁, ξ₁, rfl⟩ := hx
    obtain ⟨k₂, a₂, ξ₂, rfl⟩ := hy
    refine ⟨k₁ + k₂, Fin.append a₁ a₂, Fin.append ξ₁ ξ₂, ?_⟩
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [Fin.append_left]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [Fin.append_right]

private noncomputable def conjCP {K₁ K₂ : Type}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (V : K₁ →L[ℂ] K₂) : (K₂ →L[ℂ] K₂) →CP (K₁ →L[ℂ] K₁) where
  toFun T := V.adjoint ∘L T ∘L V
  map_add' T₁ T₂ := by ext x; simp
  map_smul' c T := by ext x; simp
  map_cstarMatrix_nonneg' k M hM := by
    rw [cstarMatrix_clm_nonneg_iff] at hM ⊢
    intro x
    have hx := hM (fun i => V (x i))
    simpa [ContinuousLinearMap.adjoint_inner_right, CStarMatrix.map_apply] using hx

/-! ## Step 3: Minimal Stinespring dilation on `A ⊗[ℂ] H` -/

section Stinespring

variable {A H : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def PreStinespring (_φ : A →CP (H →L[ℂ] H)) : Type := A ⊗[ℂ] H

private noncomputable instance (φ : A →CP (H →L[ℂ] H)) : AddCommGroup (PreStinespring φ) :=
  inferInstanceAs (AddCommGroup (A ⊗[ℂ] H))

private noncomputable instance (φ : A →CP (H →L[ℂ] H)) : Module ℂ (PreStinespring φ) :=
  inferInstanceAs (Module ℂ (A ⊗[ℂ] H))

private noncomputable def toPre (φ : A →CP (H →L[ℂ] H)) : (A ⊗[ℂ] H) ≃ₗ[ℂ] PreStinespring φ :=
  LinearEquiv.refl ℂ _

private noncomputable def ofPre (φ : A →CP (H →L[ℂ] H)) : PreStinespring φ ≃ₗ[ℂ] (A ⊗[ℂ] H) :=
  LinearEquiv.refl ℂ _

@[simp]
private lemma ofPre_toPre (φ : A →CP (H →L[ℂ] H)) (x : A ⊗[ℂ] H) :
    ofPre φ (toPre φ x) = x := rfl

@[simp]
private lemma toPre_ofPre (φ : A →CP (H →L[ℂ] H)) (x : PreStinespring φ) :
    toPre φ (ofPre φ x) = x := rfl

variable (φ : A →CP (H →L[ℂ] H))

private noncomputable def stinespringInnerLeft (a₂ : A) (ξ₂ : H) : (A ⊗[ℂ] H) →ₗ[ℂ] ℂ :=
  TensorProduct.lift
    { toFun := fun a₁ =>
        { toFun := fun ξ₁ => ⟪(φ (star a₁ * a₂)) ξ₂, ξ₁⟫_ℂ
          map_add' := fun u v => by simp
          map_smul' := fun c u => by simp }
      map_add' := fun a₁ a₁' => by
        ext ξ₁
        simp [star_add, add_mul, map_add]
      map_smul' := fun c a₁ => by
        ext ξ₁
        simp [star_smul, map_smul]; ring }

private noncomputable def stinespringInnerLin (x : A ⊗[ℂ] H) : (A ⊗[ℂ] H) →ₗ[ℂ] ℂ :=
  TensorProduct.lift
    { toFun := fun a₂ =>
        { toFun := fun ξ₂ => star (stinespringInnerLeft φ a₂ ξ₂ x)
          map_add' := fun u v => by
            have hadd : stinespringInnerLeft φ a₂ (u + v) x =
                stinespringInnerLeft φ a₂ u x + stinespringInnerLeft φ a₂ v x := by
              induction x using TensorProduct.induction_on with
              | zero => simp
              | tmul a₁ ξ₁ => simp [stinespringInnerLeft, map_add]
              | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]; ring
            simp [hadd]
          map_smul' := fun c u => by
            have hsmul : stinespringInnerLeft φ a₂ (c • u) x =
                star c * stinespringInnerLeft φ a₂ u x := by
              induction x using TensorProduct.induction_on with
              | zero => simp
              | tmul a₁ ξ₁ => simp [stinespringInnerLeft, map_smul]; ring
              | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂, mul_add]
            simp [hsmul] }
      map_add' := fun a₂ a₂' => by
        ext ξ₂
        have hadd : stinespringInnerLeft φ (a₂ + a₂') ξ₂ x =
            stinespringInnerLeft φ a₂ ξ₂ x + stinespringInnerLeft φ a₂' ξ₂ x := by
          induction x using TensorProduct.induction_on with
          | zero => simp
          | tmul a₁ ξ₁ => simp [stinespringInnerLeft, mul_add, map_add]
          | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]; ring
        simp [hadd]
      map_smul' := fun c a₂ => by
        ext ξ₂
        have hsmul : stinespringInnerLeft φ (c • a₂) ξ₂ x =
            star c * stinespringInnerLeft φ a₂ ξ₂ x := by
          induction x using TensorProduct.induction_on with
          | zero => simp
          | tmul a₁ ξ₁ => simp [stinespringInnerLeft, map_smul]; ring
          | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂, mul_add]
        simp [hsmul] }

private noncomputable def stinespringInner (x y : A ⊗[ℂ] H) : ℂ :=
  stinespringInnerLin φ x y

private lemma stinespringInner_tmul (a₁ a₂ : A) (ξ₁ ξ₂ : H) :
    stinespringInner φ (a₁ ⊗ₜ[ℂ] ξ₁) (a₂ ⊗ₜ[ℂ] ξ₂) =
      ⟪ξ₁, (φ (star a₁ * a₂)) ξ₂⟫_ℂ := by
  simp [stinespringInner, stinespringInnerLin, stinespringInnerLeft]

private lemma stinespringInner_add_left (x₁ x₂ y : A ⊗[ℂ] H) :
    stinespringInner φ (x₁ + x₂) y = stinespringInner φ x₁ y + stinespringInner φ x₂ y := by
  induction y using TensorProduct.induction_on with
  | zero => simp [stinespringInner]
  | tmul a₂ ξ₂ => simp [stinespringInner, stinespringInnerLin, map_add]
  | add y₁ y₂ hy₁ hy₂ =>
    simp only [stinespringInner, map_add] at hy₁ hy₂ ⊢
    rw [hy₁, hy₂]
    ring

private lemma stinespringInner_smul_left (c : ℂ) (x y : A ⊗[ℂ] H) :
    stinespringInner φ (c • x) y = star c * stinespringInner φ x y := by
  induction y using TensorProduct.induction_on with
  | zero => simp [stinespringInner]
  | tmul a₂ ξ₂ => simp [stinespringInner, stinespringInnerLin, map_smul]
  | add y₁ y₂ hy₁ hy₂ =>
    simp only [stinespringInner, map_add] at hy₁ hy₂ ⊢
    rw [hy₁, hy₂, mul_add]

private lemma stinespringInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → A ⊗[ℂ] H)
    (y : A ⊗[ℂ] H) :
    stinespringInner φ (∑ i ∈ s, f i) y = ∑ i ∈ s, stinespringInner φ (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using stinespringInner_smul_left φ 0 0 y
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, stinespringInner_add_left, ih]

private lemma stinespringInner_sum_right {ι : Type*} (x : A ⊗[ℂ] H) (s : Finset ι)
    (g : ι → A ⊗[ℂ] H) :
    stinespringInner φ x (∑ j ∈ s, g j) = ∑ j ∈ s, stinespringInner φ x (g j) :=
  map_sum (stinespringInnerLin φ x) g s

private lemma stinespringInner_conj_symm (x y : A ⊗[ℂ] H) :
    star (stinespringInner φ y x) = stinespringInner φ x y := by
  induction x using TensorProduct.induction_on with
  | zero =>
    have h0 : stinespringInner φ y 0 = 0 := map_zero _
    have h0' : stinespringInner φ 0 y = 0 := by
      simpa using stinespringInner_smul_left φ 0 0 y
    simp [h0, h0']
  | tmul a₁ ξ₁ =>
    induction y using TensorProduct.induction_on with
    | zero =>
      have h0 : stinespringInner φ 0 (a₁ ⊗ₜ[ℂ] ξ₁) = 0 := by
        simpa using stinespringInner_smul_left φ 0 0 (a₁ ⊗ₜ[ℂ] ξ₁)
      have h0' : stinespringInner φ (a₁ ⊗ₜ[ℂ] ξ₁) 0 = 0 := map_zero _
      simp [h0, h0']
    | tmul a₂ ξ₂ =>
      rw [stinespringInner_tmul, stinespringInner_tmul]
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        ← cp_map_star, star_mul, star_star, RCLike.star_def, inner_conj_symm]
    | add y₁ y₂ hy₁ hy₂ =>
      rw [stinespringInner_add_left]
      dsimp only [stinespringInner] at hy₁ hy₂ ⊢
      rw [map_add, star_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [stinespringInner_add_left]
    dsimp only [stinespringInner] at hx₁ hx₂ ⊢
    rw [map_add, star_add, hx₁, hx₂]

private lemma stinespringInner_sum {k : ℕ} (a : Fin k → A) (ξ : Fin k → H) :
    stinespringInner φ (∑ i : Fin k, a i ⊗ₜ[ℂ] ξ i) (∑ j : Fin k, a j ⊗ₜ[ℂ] ξ j) =
      ∑ i : Fin k, ∑ j : Fin k, ⟪ξ i, (φ (star (a i) * a j)) (ξ j)⟫_ℂ := by
  rw [stinespringInner_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [stinespringInner_sum_right]
  refine Finset.sum_congr rfl fun j _ => stinespringInner_tmul φ _ _ _ _

private lemma stinespringInner_nonneg (x : A ⊗[ℂ] H) :
    0 ≤ stinespringInner φ x x := by
  obtain ⟨k, a, ξ, rfl⟩ := tensor_exists_fin_sum x
  rw [stinespringInner_sum]
  by_cases hk : 0 < k
  · let Z : CStarMatrix (Fin k) (Fin k) A :=
      CStarMatrix.ofMatrix (Matrix.of fun u j => if u = ⟨0, hk⟩ then a j else 0)
    have hZ_apply : ∀ u j : Fin k, Z u j = if u = ⟨0, hk⟩ then a j else 0 := fun u j => rfl
    have hM : 0 ≤ star Z * Z := star_mul_self_nonneg Z
    have hMφ : 0 ≤ (star Z * Z).map φ := φ.map_cstarMatrix_nonneg (star Z * Z) hM
    rw [cstarMatrix_clm_nonneg_iff] at hMφ
    have hsum := hMφ ξ
    have hentry : ∀ i j : Fin k, ((star Z * Z).map φ) i j = φ (star (a i) * a j) := fun i j => by
      rw [CStarMatrix.map_apply, CStarMatrix.mul_apply]
      congr 1
      simp only [CStarMatrix.star_apply, hZ_apply]
      rw [Finset.sum_eq_single ⟨0, hk⟩]
      · simp
      · intro u _ hu; simp [hu]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hentry] at hsum
    exact hsum
  · have hk0 : k = 0 := Nat.eq_zero_of_not_pos hk
    subst hk0
    simp

private noncomputable abbrev preStinespringCore : PreInnerProductSpace.Core ℂ (PreStinespring φ) where
  inner x y := stinespringInner φ (ofPre φ x) (ofPre φ y)
  conj_inner_symm x y := by
    simpa [RCLike.star_def] using stinespringInner_conj_symm φ (ofPre φ x) (ofPre φ y)
  re_inner_nonneg x := (Complex.nonneg_iff.mp (stinespringInner_nonneg φ (ofPre φ x))).1
  add_left x y z := stinespringInner_add_left φ (ofPre φ x) (ofPre φ y) (ofPre φ z)
  smul_left x y c := stinespringInner_smul_left φ c (ofPre φ x) (ofPre φ y)

private noncomputable instance : SeminormedAddCommGroup (PreStinespring φ) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := preStinespringCore φ)

private noncomputable instance : InnerProductSpace ℂ (PreStinespring φ) :=
  InnerProductSpace.ofCore (preStinespringCore φ)

private lemma preStinespring_inner_def (x y : PreStinespring φ) :
    ⟪x, y⟫_ℂ = stinespringInner φ (ofPre φ x) (ofPre φ y) := rfl

private lemma preStinespring_norm_sq (x : PreStinespring φ) :
    (‖x‖ ^ 2 : ℂ) = stinespringInner φ (ofPre φ x) (ofPre φ x) := by
  have h0 : 0 ≤ stinespringInner φ (ofPre φ x) (ofPre φ x) :=
    stinespringInner_nonneg φ (ofPre φ x)
  have hre : ‖x‖ ^ 2 = (stinespringInner φ (ofPre φ x) (ofPre φ x)).re := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    rfl
  apply Complex.ext
  · simpa [← Complex.ofReal_pow] using hre
  · simpa [← Complex.ofReal_pow] using (Complex.nonneg_iff.mp h0).2

private abbrev StinespringSpace : Type := UniformSpace.Completion (PreStinespring φ)

private noncomputable def stinespringMulPre (a : A) : PreStinespring φ →L[ℂ] PreStinespring φ :=
  (toPre φ).toLinearMap.comp
    ((TensorProduct.map (LinearMap.mul ℂ A a) LinearMap.id).comp (ofPre φ).toLinearMap) |>.mkContinuous
    ‖a‖ fun x => by
      rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow,
        ← RCLike.ofReal_le_ofReal (K := ℂ)]
      simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_pow]
      rw [preStinespring_norm_sq, preStinespring_norm_sq]
      obtain ⟨k, b, ξ, hx⟩ := tensor_exists_fin_sum (ofPre φ x)
      by_cases hk : 0 < k
      · have hxact : ofPre φ (((toPre φ).toLinearMap.comp
            ((TensorProduct.map (LinearMap.mul ℂ A a) (LinearMap.id : H →ₗ[ℂ] H)).comp
              (ofPre φ).toLinearMap)) x) = ∑ i : Fin k, (a * b i) ⊗ₜ[ℂ] ξ i := by
          change (TensorProduct.map (LinearMap.mul ℂ A a) LinearMap.id) (ofPre φ x) = _
          rw [hx, map_sum]
          refine Finset.sum_congr rfl fun i _ => by simp
        rw [hxact, hx, stinespringInner_sum, stinespringInner_sum]
        let d : A := algebraMap ℝ A (‖a‖ ^ 2) - star a * a
        have hd : 0 ≤ d := sub_nonneg.mpr CStarAlgebra.star_mul_le_algebraMap_norm_sq
        let r : A := CFC.sqrt d
        have hr_star : star r = r := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg d)).star_eq
        have hr_sq : r * r = d := CFC.sqrt_mul_sqrt_self d
        let Z : CStarMatrix (Fin k) (Fin k) A :=
          CStarMatrix.ofMatrix (Matrix.of fun u j => if u = ⟨0, hk⟩ then r * b j else 0)
        have hZ_apply : ∀ u j : Fin k, Z u j = if u = ⟨0, hk⟩ then r * b j else 0 :=
          fun u j => rfl
        have hMφ : 0 ≤ (star Z * Z).map φ :=
          φ.map_cstarMatrix_nonneg (star Z * Z) (star_mul_self_nonneg Z)
        rw [cstarMatrix_clm_nonneg_iff] at hMφ
        have hsum := hMφ ξ
        have hentry : ∀ i j : Fin k, ((star Z * Z).map φ) i j =
            (‖a‖ ^ 2 : ℂ) • φ (star (b i) * b j) - φ (star (a * b i) * (a * b j)) := fun i j => by
          rw [CStarMatrix.map_apply, CStarMatrix.mul_apply]
          have hcalc : (∑ u : Fin k, (star Z) i u * Z u j) =
              (‖a‖ ^ 2 : ℂ) • (star (b i) * b j) - star (a * b i) * (a * b j) := by
            simp only [CStarMatrix.star_apply, hZ_apply]
            rw [Finset.sum_eq_single ⟨0, hk⟩]
            · simp only [↓reduceIte, star_mul, hr_star, mul_assoc]
              calc star (b i) * (r * (r * b j))
                  = star (b i) * ((r * r) * b j) := by simp [mul_assoc]
                _ = star (b i) * ((algebraMap ℝ A (‖a‖ ^ 2) - star a * a) * b j) := by rw [hr_sq]
                _ = (‖a‖ ^ 2 : ℂ) • (star (b i) * b j) -
                      star (b i) * (star a * (a * b j)) := by
                    simp only [sub_mul, mul_sub, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
                      one_mul, mul_smul_comm, mul_assoc]
                    rw [← Complex.coe_smul, Complex.ofReal_pow]
            · intro u _ hu; simp [hu]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          rw [hcalc, map_sub, map_smul]
        simp_rw [hentry, sub_apply, smul_apply, inner_sub_right, inner_smul_right,
          Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
        simpa [sub_nonneg] using hsum
      · have hk0 : k = 0 := Nat.eq_zero_of_not_pos hk
        subst hk0
        have h0 : ofPre φ x = 0 := by simpa using hx
        simp [h0, stinespringInner]

private lemma stinespringMulPre_apply (a : A) (b : A) (ξ : H) :
    stinespringMulPre φ a (toPre φ (b ⊗ₜ[ℂ] ξ)) = toPre φ ((a * b) ⊗ₜ[ℂ] ξ) := rfl

private noncomputable def stinespringRep :
    A →⋆ₐ[ℂ] (StinespringSpace φ →L[ℂ] StinespringSpace φ) where
  toFun a := (stinespringMulPre φ a).completion
  map_one' := by
    ext z
    induction z using Completion.induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih z =>
      have h1 : stinespringMulPre φ 1 z = z := by
        obtain ⟨k, b, ξ, hx⟩ := tensor_exists_fin_sum (ofPre φ z)
        apply (ofPre φ).injective
        change (TensorProduct.map (LinearMap.mul ℂ A 1) LinearMap.id) (ofPre φ z) = ofPre φ z
        rw [hx, map_sum]
        refine Finset.sum_congr rfl fun i _ => by simp
      simp [h1]
  map_mul' a₁ a₂ := by
    ext z
    induction z using Completion.induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih z =>
      have hmul : stinespringMulPre φ (a₁ * a₂) z =
          stinespringMulPre φ a₁ (stinespringMulPre φ a₂ z) := by
        obtain ⟨k, b, ξ, hx⟩ := tensor_exists_fin_sum (ofPre φ z)
        apply (ofPre φ).injective
        change (TensorProduct.map (LinearMap.mul ℂ A (a₁ * a₂)) LinearMap.id) (ofPre φ z) =
          (TensorProduct.map (LinearMap.mul ℂ A a₁) LinearMap.id)
            ((TensorProduct.map (LinearMap.mul ℂ A a₂) LinearMap.id) (ofPre φ z))
        rw [hx, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => by simp [mul_assoc]
      simp [hmul]
  map_zero' := by
    ext z
    induction z using Completion.induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih z =>
      have h0 : stinespringMulPre φ 0 z = 0 := by
        obtain ⟨k, b, ξ, hx⟩ := tensor_exists_fin_sum (ofPre φ z)
        apply (ofPre φ).injective
        change (TensorProduct.map (LinearMap.mul ℂ A 0) LinearMap.id) (ofPre φ z) = 0
        rw [hx, map_sum]
        simp
      simp [h0, Completion.coe_zero]
  map_add' a₁ a₂ := by
    ext z
    induction z using Completion.induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih z =>
      have hadd : stinespringMulPre φ (a₁ + a₂) z =
          stinespringMulPre φ a₁ z + stinespringMulPre φ a₂ z := by
        obtain ⟨k, b, ξ, hx⟩ := tensor_exists_fin_sum (ofPre φ z)
        apply (ofPre φ).injective
        change (TensorProduct.map (LinearMap.mul ℂ A (a₁ + a₂)) LinearMap.id) (ofPre φ z) =
          (TensorProduct.map (LinearMap.mul ℂ A a₁) LinearMap.id) (ofPre φ z) +
          (TensorProduct.map (LinearMap.mul ℂ A a₂) LinearMap.id) (ofPre φ z)
        rw [hx, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by simp [add_tmul]
      simp only [add_apply, ContinuousLinearMap.completion_apply_coe, hadd, Completion.coe_add]
  commutes' c := by
    ext z
    induction z using Completion.induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih z =>
      have hsm : stinespringMulPre φ (algebraMap ℂ A c) z = c • z := by
        obtain ⟨k, b, ξ, hx⟩ := tensor_exists_fin_sum (ofPre φ z)
        apply (ofPre φ).injective
        change (TensorProduct.map (LinearMap.mul ℂ A (algebraMap ℂ A c)) LinearMap.id)
          (ofPre φ z) = c • ofPre φ z
        rw [hx, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => by
          simp [Algebra.algebraMap_eq_smul_one, smul_tmul']
      simp only [ContinuousLinearMap.completion_apply_coe, Algebra.algebraMap_eq_smul_one,
        smul_apply]
      rw [← Algebra.algebraMap_eq_smul_one, hsm, Completion.coe_smul]
      rfl
  map_star' a := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine (ContinuousLinearMap.eq_adjoint_iff (stinespringMulPre φ (star a)).completion
      (stinespringMulPre φ a).completion).mpr fun x y => ?_
    induction x, y using Completion.induction_on₂ with
    | hp => apply isClosed_eq <;> fun_prop
    | ih x y =>
      simp only [ContinuousLinearMap.completion_apply_coe, Completion.inner_coe]
      obtain ⟨k₁, b₁, ξ₁, hx⟩ := tensor_exists_fin_sum (ofPre φ x)
      obtain ⟨k₂, b₂, ξ₂, hy⟩ := tensor_exists_fin_sum (ofPre φ y)
      rw [preStinespring_inner_def, preStinespring_inner_def]
      have hl : ofPre φ (stinespringMulPre φ (star a) x) =
          ∑ i : Fin k₁, (star a * b₁ i) ⊗ₜ[ℂ] ξ₁ i := by
        change (TensorProduct.map (LinearMap.mul ℂ A (star a)) LinearMap.id) (ofPre φ x) = _
        rw [hx, map_sum]; refine Finset.sum_congr rfl fun i _ => by simp
      have hr : ofPre φ (stinespringMulPre φ a y) =
          ∑ j : Fin k₂, (a * b₂ j) ⊗ₜ[ℂ] ξ₂ j := by
        change (TensorProduct.map (LinearMap.mul ℂ A a) LinearMap.id) (ofPre φ y) = _
        rw [hy, map_sum]; refine Finset.sum_congr rfl fun j _ => by simp
      rw [hl, hr, hx, hy, stinespringInner_sum_left, stinespringInner_sum_left]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [stinespringInner_sum_right, stinespringInner_sum_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [stinespringInner_tmul, stinespringInner_tmul]
      simp [star_mul, mul_assoc]

private noncomputable def stinespringV : H →L[ℂ] StinespringSpace φ :=
  ({ toFun := fun ξ => (toPre φ ((1 : A) ⊗ₜ[ℂ] ξ) : StinespringSpace φ)
     map_add' := fun u v => by rw [tmul_add, map_add, Completion.coe_add]
     map_smul' := fun c u => by rw [tmul_smul, map_smul, Completion.coe_smul]; rfl } :
      H →ₗ[ℂ] StinespringSpace φ).mkContinuous (√‖φ 1‖) fun ξ => by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (norm_nonneg _)]
    change ‖(toPre φ ((1 : A) ⊗ₜ[ℂ] ξ) : StinespringSpace φ)‖ ^ 2 ≤ ‖φ 1‖ * ‖ξ‖ ^ 2
    rw [Completion.norm_coe]
    have hsq : ‖toPre φ ((1 : A) ⊗ₜ[ℂ] ξ)‖ ^ 2 = (⟪ξ, (φ 1) ξ⟫_ℂ).re := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), preStinespring_inner_def]
      simp [stinespringInner_tmul]
    rw [hsq]
    calc (⟪ξ, (φ 1) ξ⟫_ℂ).re ≤ ‖⟪ξ, (φ 1) ξ⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖ξ‖ * ‖(φ 1) ξ‖ := norm_inner_le_norm _ _
      _ ≤ ‖ξ‖ * (‖φ 1‖ * ‖ξ‖) := mul_le_mul_of_nonneg_left ((φ 1).le_opNorm ξ) (norm_nonneg _)
      _ = ‖φ 1‖ * ‖ξ‖ ^ 2 := by ring

private lemma stinespringV_apply (ξ : H) :
    stinespringV φ ξ = (toPre φ ((1 : A) ⊗ₜ[ℂ] ξ) : StinespringSpace φ) := rfl

private lemma stinespring_sandwich (a : A) :
    (stinespringV φ).adjoint ∘L stinespringRep φ a ∘L stinespringV φ = φ a := by
  ext η
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ)]
  let ξ := ((stinespringV φ).adjoint ∘L stinespringRep φ a ∘L stinespringV φ - φ a) η
  change ⟪ξ, ((stinespringV φ).adjoint ∘L stinespringRep φ a ∘L stinespringV φ - φ a) η⟫_ℂ = 0
  rw [sub_apply, inner_sub_right]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, stinespringV_apply, stinespringV_apply]
  have hrep : stinespringRep φ a (toPre φ ((1 : A) ⊗ₜ[ℂ] η) : StinespringSpace φ) =
      (toPre φ (a ⊗ₜ[ℂ] η) : StinespringSpace φ) := by
    change (stinespringMulPre φ a).completion (toPre φ ((1 : A) ⊗ₜ[ℂ] η) : StinespringSpace φ) = _
    rw [ContinuousLinearMap.completion_apply_coe, stinespringMulPre_apply, mul_one]
  rw [hrep, Completion.inner_coe, preStinespring_inner_def]
  simp [stinespringInner_tmul]

end Stinespring

/-! ## Step 4: Commutant lifting for `T ∈ φ(A)'` and `ψ : B →CP φ(A)'` -/

section CommutantLift

variable {A B H : Type}
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (φ : A →CP (H →L[ℂ] H))

private lemma comm_adjoint {T : H →L[ℂ] H} (hT : ∀ a, T * φ a = φ a * T) (a : A) :
    T.adjoint * φ a = φ a * T.adjoint := by
  have h1 := congrArg star (hT (star a))
  simp only [star_mul, cp_map_star, star_star] at h1
  rw [← ContinuousLinearMap.star_eq_adjoint]
  exact h1.symm

private noncomputable def commLiftPre (T : H →L[ℂ] H) (hT : ∀ a, T * φ a = φ a * T) :
    PreStinespring φ →L[ℂ] PreStinespring φ :=
  (toPre φ).toLinearMap.comp
    ((TensorProduct.map LinearMap.id (T : H →ₗ[ℂ] H)).comp (ofPre φ).toLinearMap) |>.mkContinuous
    ‖T‖ fun x => by
      rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow,
        ← RCLike.ofReal_le_ofReal (K := ℂ)]
      simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_pow]
      rw [preStinespring_norm_sq, preStinespring_norm_sq]
      obtain ⟨k, a, ξ, hx⟩ := tensor_exists_fin_sum (ofPre φ x)
      have hact : ofPre φ (((toPre φ).toLinearMap.comp
          ((TensorProduct.map (LinearMap.id : A →ₗ[ℂ] A) (T : H →ₗ[ℂ] H)).comp
            (ofPre φ).toLinearMap)) x) = ∑ i : Fin k, a i ⊗ₜ[ℂ] T (ξ i) := by
        change (TensorProduct.map LinearMap.id (T : H →ₗ[ℂ] H)) (ofPre φ x) = _
        rw [hx, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp
      rw [hact, hx, stinespringInner_sum, stinespringInner_sum]
      let R : H →L[ℂ] H := (‖T‖ ^ 2 : ℝ) • (1 : H →L[ℂ] H) - T.adjoint * T
      have hR_pos : 0 ≤ R := by
        rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
        intro v
        have hv : ⟪R v, v⟫_ℂ = ((‖T‖ ^ 2 * ‖v‖ ^ 2 - ‖T v‖ ^ 2 : ℝ) : ℂ) := by
          simp only [R, sub_apply, smul_apply, one_apply_eq_self, mul_apply_eq_comp,
            inner_sub_left, ContinuousLinearMap.adjoint_inner_left]
          rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal,
            inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
          simp only [Complex.coe_algebraMap]
          push_cast
          ring
        rw [hv]
        refine ⟨by simp only [RCLike.re_to_complex, Complex.ofReal_re], ?_⟩
        have hTv : ‖T v‖ ≤ ‖T‖ * ‖v‖ := T.le_opNorm v
        have hTv2 : ‖T v‖ ^ 2 ≤ (‖T‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hTv 2
        simp only [RCLike.re_to_complex, Complex.ofReal_re]
        nlinarith [hTv2]
      have hR_comm : ∀ c, R * φ c = φ c * R := fun c => by
        simp only [R, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
          mul_assoc, hT c]
        rw [← mul_assoc T.adjoint (φ c) T, comm_adjoint φ hT c, mul_assoc]
      let S : H →L[ℂ] H := CFC.sqrt R
      have hS_sa : S.adjoint = S := by
        rw [← ContinuousLinearMap.star_eq_adjoint]
        exact (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg R)).star_eq
      have hS_sq : S * S = R := CFC.sqrt_mul_sqrt_self R
      have hS_comm : ∀ c, S * φ c = φ c * S := fun c =>
        Commute.cfcₙ_nnreal (hR_comm c) NNReal.sqrt
      have hdiff : ((‖T‖ ^ 2 : ℂ) * ∑ i : Fin k, ∑ j : Fin k, ⟪ξ i, (φ (star (a i) * a j)) (ξ j)⟫_ℂ) -
          ∑ i : Fin k, ∑ j : Fin k, ⟪T (ξ i), (φ (star (a i) * a j)) (T (ξ j))⟫_ℂ =
          ∑ i : Fin k, ∑ j : Fin k, ⟪S (ξ i), (φ (star (a i) * a j)) (S (ξ j))⟫_ℂ := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hcomm_ij := hT (star (a i) * a j)
        have h1 : ⟪T (ξ i), (φ (star (a i) * a j)) (T (ξ j))⟫_ℂ =
            ⟪ξ i, (T.adjoint * T) ((φ (star (a i) * a j)) (ξ j))⟫_ℂ := by
          have hTij := congrFun (congrArg DFunLike.coe hcomm_ij) (ξ j)
          simp only [mul_apply_eq_comp] at hTij
          rw [← hTij, mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]
        have h2 : ⟪S (ξ i), (φ (star (a i) * a j)) (S (ξ j))⟫_ℂ =
            ⟪ξ i, R ((φ (star (a i) * a j)) (ξ j))⟫_ℂ := by
          have hSij := congrFun (congrArg DFunLike.coe (hS_comm (star (a i) * a j))) (ξ j)
          simp only [mul_apply_eq_comp] at hSij
          rw [← hSij, ← ContinuousLinearMap.adjoint_inner_right, hS_sa]
          have hS2 : S (S ((φ (star (a i) * a j)) (ξ j))) =
              R ((φ (star (a i) * a j)) (ξ j)) := by
            have := congrFun (congrArg DFunLike.coe hS_sq) ((φ (star (a i) * a j)) (ξ j))
            simpa [mul_apply_eq_comp] using this
          rw [hS2]
        rw [h1, h2]
        simp only [R, sub_apply, smul_apply, one_apply_eq_self, inner_sub_right]
        rw [← Complex.coe_smul, inner_smul_right]
        push_cast
        rfl
      rw [← sub_nonneg, hdiff, ← stinespringInner_sum]
      exact stinespringInner_nonneg φ _

private noncomputable def commLiftOp (T : H →L[ℂ] H) (hT : ∀ a, T * φ a = φ a * T) :
    StinespringSpace φ →L[ℂ] StinespringSpace φ :=
  (commLiftPre φ T hT).completion

private lemma commLiftOp_comm_rep (T : H →L[ℂ] H) (hT : ∀ a, T * φ a = φ a * T) (a : A) :
    commLiftOp φ T hT * stinespringRep φ a = stinespringRep φ a * commLiftOp φ T hT := by
  ext z
  induction z using Completion.induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih z =>
    simp only [commLiftOp, stinespringRep, mul_apply_eq_comp,
      ContinuousLinearMap.completion_apply_coe, StarAlgHom.coe_mk]
    congr 1
    obtain ⟨k, b, ξ, hx⟩ := tensor_exists_fin_sum (ofPre φ z)
    apply (ofPre φ).injective
    change (TensorProduct.map LinearMap.id (T : H →ₗ[ℂ] H))
      ((TensorProduct.map (LinearMap.mul ℂ A a) LinearMap.id) (ofPre φ z)) =
      (TensorProduct.map (LinearMap.mul ℂ A a) LinearMap.id)
      ((TensorProduct.map LinearMap.id (T : H →ₗ[ℂ] H)) (ofPre φ z))
    rw [hx, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => by simp

private lemma commLiftOp_sandwich (T : H →L[ℂ] H) (hT : ∀ a, T * φ a = φ a * T) (a : A) :
    (stinespringV φ).adjoint ∘L (commLiftOp φ T hT * stinespringRep φ a) ∘L stinespringV φ =
      T * φ a := by
  ext η
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ)]
  let ξ := ((stinespringV φ).adjoint ∘L (commLiftOp φ T hT * stinespringRep φ a) ∘L
    stinespringV φ - T * φ a) η
  change ⟪ξ, ((stinespringV φ).adjoint ∘L (commLiftOp φ T hT * stinespringRep φ a) ∘L
    stinespringV φ - T * φ a) η⟫_ℂ = 0
  rw [sub_apply, inner_sub_right]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, stinespringV_apply, stinespringV_apply]
  have hact : (commLiftOp φ T hT * stinespringRep φ a)
      (toPre φ ((1 : A) ⊗ₜ[ℂ] η) : StinespringSpace φ) =
      (toPre φ (a ⊗ₜ[ℂ] T η) : StinespringSpace φ) := by
    simp only [commLiftOp, stinespringRep, mul_apply_eq_comp,
      ContinuousLinearMap.completion_apply_coe, StarAlgHom.coe_mk]
    congr 1
    rw [stinespringMulPre_apply, mul_one]
    rfl
  rw [hact, Completion.inner_coe, preStinespring_inner_def, ofPre_toPre, ofPre_toPre,
    stinespringInner_tmul, star_one, one_mul]
  have hcomm := congrFun (congrArg DFunLike.coe (hT a)) η
  simp only [mul_apply_eq_comp] at hcomm
  rw [← hcomm]
  simp

private lemma commLiftOp_add (T₁ T₂ : H →L[ℂ] H) (h₁ : ∀ a, T₁ * φ a = φ a * T₁)
    (h₂ : ∀ a, T₂ * φ a = φ a * T₂) (h₁₂ : ∀ a, (T₁ + T₂) * φ a = φ a * (T₁ + T₂)) :
    commLiftOp φ (T₁ + T₂) h₁₂ = commLiftOp φ T₁ h₁ + commLiftOp φ T₂ h₂ := by
  ext z
  refine Completion.induction_on z
    (isClosed_eq (commLiftOp φ (T₁ + T₂) h₁₂).continuous
      ((commLiftOp φ T₁ h₁).continuous.add (commLiftOp φ T₂ h₂).continuous)) fun z => ?_
  simp only [commLiftOp, add_apply, ContinuousLinearMap.completion_apply_coe]
  rw [← Completion.coe_add]
  congr 1
  obtain ⟨k, a, ξ, hx⟩ := tensor_exists_fin_sum (ofPre φ z)
  apply (ofPre φ).injective
  change (TensorProduct.map LinearMap.id ((T₁ + T₂ : H →L[ℂ] H) : H →ₗ[ℂ] H)) (ofPre φ z) =
    (TensorProduct.map LinearMap.id (T₁ : H →ₗ[ℂ] H)) (ofPre φ z) +
    (TensorProduct.map LinearMap.id (T₂ : H →ₗ[ℂ] H)) (ofPre φ z)
  rw [hx, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by simp [tmul_add]

private lemma commLiftOp_smul (c : ℂ) (T : H →L[ℂ] H) (hT : ∀ a, T * φ a = φ a * T)
    (hcT : ∀ a, (c • T) * φ a = φ a * (c • T)) :
    commLiftOp φ (c • T) hcT = c • commLiftOp φ T hT := by
  ext z
  refine Completion.induction_on z
    (isClosed_eq (commLiftOp φ (c • T) hcT).continuous
      ((commLiftOp φ T hT).continuous.const_smul c)) fun z => ?_
  simp only [commLiftOp, smul_apply, ContinuousLinearMap.completion_apply_coe]
  rw [← Completion.coe_smul]
  congr 1
  obtain ⟨k, a, ξ, hx⟩ := tensor_exists_fin_sum (ofPre φ z)
  apply (ofPre φ).injective
  change (TensorProduct.map LinearMap.id ((c • T : H →L[ℂ] H) : H →ₗ[ℂ] H)) (ofPre φ z) =
    c • (TensorProduct.map LinearMap.id (T : H →ₗ[ℂ] H)) (ofPre φ z)
  rw [hx, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => by simp [tmul_smul]

private lemma commLiftCP_pre_nonneg (ψ : B →CP (H →L[ℂ] H))
    (hcomm : ∀ a b, φ a * ψ b = ψ b * φ a) {k : ℕ}
    (M : CStarMatrix (Fin k) (Fin k) B) (hM : 0 ≤ M) (x : Fin k → PreStinespring φ) :
    0 ≤ ∑ i : Fin k, ∑ j : Fin k,
      ⟪(x i : StinespringSpace φ),
        commLiftOp φ (ψ (M i j)) (fun a => (hcomm a (M i j)).symm) (x j : StinespringSpace φ)⟫_ℂ := by
  choose m_i a_i ξ_i hx_i using fun i : Fin k => tensor_exists_fin_sum (ofPre φ (x i))
  let m : ℕ := Finset.univ.sup m_i
  let a : Fin k → Fin m → A := fun i r =>
    if hr : r.1 < m_i i then a_i i ⟨r.1, hr⟩ else 0
  let ξ : Fin k → Fin m → H := fun i r =>
    if hr : r.1 < m_i i then ξ_i i ⟨r.1, hr⟩ else 0
  have hx_eq : ∀ i : Fin k, ofPre φ (x i) = ∑ r : Fin m, a i r ⊗ₜ[ℂ] ξ i r := fun i => by
    obtain ⟨d, hmd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (Finset.mem_univ i) : m_i i ≤ m)
    rw [hx_i i]
    have hsum_cast : ∑ r : Fin m, a i r ⊗ₜ[ℂ] ξ i r =
        ∑ r : Fin (m_i i + d), a i (Fin.cast hmd.symm r) ⊗ₜ[ℂ] ξ i (Fin.cast hmd.symm r) :=
      (Equiv.sum_comp (Fin.castOrderIso hmd.symm).toEquiv
        (fun r => a i r ⊗ₜ[ℂ] ξ i r)).symm
    rw [hsum_cast, Fin.sum_univ_add]
    have h1 : ∑ r : Fin (m_i i), a i (Fin.cast hmd.symm (Fin.castAdd d r)) ⊗ₜ[ℂ]
        ξ i (Fin.cast hmd.symm (Fin.castAdd d r)) = ∑ r : Fin (m_i i), a_i i r ⊗ₜ[ℂ] ξ_i i r := by
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [a, ξ, r.2]
    have h2 : ∑ r : Fin d, a i (Fin.cast hmd.symm (Fin.natAdd (m_i i) r)) ⊗ₜ[ℂ]
        ξ i (Fin.cast hmd.symm (Fin.natAdd (m_i i) r)) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      have hnot : ¬ (m_i i + r.1 < m_i i) := by omega
      simp [a, ξ, hnot]
    rw [h1, h2, add_zero]
  by_cases hkm : 0 < k * m
  · let ekm : Fin k × Fin m ≃ Fin (k * m) := finProdFinEquiv
    let aF : Fin (k * m) → A := fun u => a (ekm.symm u).1 (ekm.symm u).2
    let N : CStarMatrix (Fin (k * m)) (Fin (k * m)) A :=
      CStarMatrix.ofMatrix (Matrix.of fun u v => star (aF u) * aF v)
    have hN : 0 ≤ N := by
      let u0 : Fin (k * m) := ⟨0, hkm⟩
      let Z : CStarMatrix (Fin (k * m)) (Fin (k * m)) A :=
        CStarMatrix.ofMatrix (Matrix.of fun w v => if w = u0 then aF v else 0)
      have hZ : star Z * Z = N := by
        ext u v
        simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply,
          Z, N, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
        rw [Finset.sum_eq_single u0]
        · simp
        · intro w _ hw; simp [hw]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [← hZ]
      exact star_mul_self_nonneg Z
    have hNφ : 0 ≤ N.map φ := φ.map_cstarMatrix_nonneg N hN
    have hS_ex : ∃ S : CStarMatrix (Fin (k * m)) (Fin (k * m)) (H →L[ℂ] H),
        S * S = N.map φ ∧ star S = S ∧
        ∀ (i₀ j₀ : Fin k) (u v : Fin (k * m)),
          ψ (M i₀ j₀) * S u v = S u v * ψ (M i₀ j₀) := by
      let eBlock := blockEquiv (k := k * m) (K := H)
      have heBlockN : 0 ≤ eBlock (N.map φ) :=
        (starAlgEquiv_nonneg_iff eBlock (N.map φ)).mp hNφ
      let S_op : BlockSpace (k * m) H →L[ℂ] BlockSpace (k * m) H := CFC.sqrt (eBlock (N.map φ))
      let S0 : CStarMatrix (Fin (k * m)) (Fin (k * m)) (H →L[ℂ] H) := eBlock.symm S_op
      have he : eBlock S0 = S_op := eBlock.apply_symm_apply S_op
      refine ⟨S0, ?_, ?_, ?_⟩
      · apply eBlock.injective
        calc eBlock (S0 * S0) = eBlock S0 * eBlock S0 := map_mul eBlock S0 S0
          _ = S_op * S_op := by rw [he]
          _ = eBlock (N.map φ) := CFC.sqrt_mul_sqrt_self (eBlock (N.map φ)) heBlockN
      · apply eBlock.injective
        calc eBlock (star S0) = star (eBlock S0) := map_star eBlock S0
          _ = star S_op := by rw [he]
          _ = S_op := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (eBlock (N.map φ)))).star_eq
          _ = eBlock S0 := he.symm
      · intro i₀ j₀
        let diagT : CStarMatrix (Fin (k * m)) (Fin (k * m)) (H →L[ℂ] H) :=
          CStarMatrix.ofMatrix (Matrix.of fun u v => if u = v then ψ (M i₀ j₀) else 0)
        have hcommN : Commute (N.map φ) diagT := by
          rw [Commute, SemiconjBy]
          apply CStarMatrix.ext
          intro u v
          simp only [CStarMatrix.mul_apply, diagT, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
            CStarMatrix.map_apply, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          exact hcomm _ (M i₀ j₀)
        have hcommOp : Commute (eBlock (N.map φ)) (eBlock diagT) := by
          rw [Commute, SemiconjBy]
          calc eBlock (N.map φ) * eBlock diagT = eBlock (N.map φ * diagT) := (map_mul eBlock _ _).symm
            _ = eBlock (diagT * N.map φ) := congrArg eBlock hcommN.eq
            _ = eBlock diagT * eBlock (N.map φ) := map_mul eBlock _ _
        have hcommS_op : Commute S_op (eBlock diagT) := hcommOp.cfcₙ_nnreal NNReal.sqrt
        have hcommS : Commute S0 diagT := by
          apply eBlock.injective
          change S_op * eBlock diagT = eBlock diagT * S_op at hcommS_op
          calc eBlock (S0 * diagT) = eBlock S0 * eBlock diagT := map_mul eBlock _ _
            _ = S_op * eBlock diagT := by rw [he]
            _ = eBlock diagT * S_op := hcommS_op
            _ = eBlock diagT * eBlock S0 := by rw [he]
            _ = eBlock (diagT * S0) := (map_mul eBlock _ _).symm
        intro u v
        have huv := CStarMatrix.ext_iff.mpr hcommS u v
        simp only [CStarMatrix.mul_apply, diagT, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
          mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte] at huv
        exact huv.symm
    obtain ⟨S, hS_sq, hS_star, hS_comm⟩ := hS_ex
    have hsum_eq : ∑ i : Fin k, ∑ j : Fin k,
        ⟪(x i : StinespringSpace φ),
          commLiftOp φ (ψ (M i j)) (fun a => (hcomm a (M i j)).symm)
            (x j : StinespringSpace φ)⟫_ℂ =
        ∑ w : Fin (k * m), ∑ i : Fin k, ∑ j : Fin k,
          ⟪∑ r : Fin m, S w (ekm (i, r)) (ξ i r),
            (ψ (M i j)) (∑ s : Fin m, S w (ekm (j, s)) (ξ j s))⟫_ℂ := by
      have hterm : ∀ i j : Fin k,
          ⟪(x i : StinespringSpace φ),
            commLiftOp φ (ψ (M i j)) (fun a => (hcomm a (M i j)).symm)
              (x j : StinespringSpace φ)⟫_ℂ =
          ∑ r : Fin m, ∑ s : Fin m,
            ⟪ξ i r, (φ (star (a i r) * a j s)) (ψ (M i j) (ξ j s))⟫_ℂ := fun i j => by
        simp only [commLiftOp, ContinuousLinearMap.completion_apply_coe, Completion.inner_coe,
          preStinespring_inner_def]
        have hlift : ofPre φ (commLiftPre φ (ψ (M i j)) (fun a => (hcomm a (M i j)).symm) (x j)) =
            ∑ s : Fin m, a j s ⊗ₜ[ℂ] ψ (M i j) (ξ j s) := by
          change (TensorProduct.map LinearMap.id (ψ (M i j) : H →ₗ[ℂ] H)) (ofPre φ (x j)) = _
          rw [hx_eq j, map_sum]
          refine Finset.sum_congr rfl fun s _ => by simp
        rw [hx_eq i, hlift, stinespringInner_sum_left]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [stinespringInner_sum_right]
        refine Finset.sum_congr rfl fun s _ => stinespringInner_tmul φ _ _ _ _
      simp_rw [hterm]
      have hNentry : ∀ i j : Fin k, ∀ r s : Fin m,
          φ (star (a i r) * a j s) =
            ∑ w : Fin (k * m), (S w (ekm (i, r))).adjoint * S w (ekm (j, s)) := by
        intro i j r s
        have huv := CStarMatrix.ext_iff.mpr hS_sq (ekm (i, r)) (ekm (j, s))
        simp only [CStarMatrix.map_apply, CStarMatrix.mul_apply, N,
          CStarMatrix.ofMatrix_apply, Matrix.of_apply, aF, Equiv.symm_apply_apply] at huv
        rw [← huv]
        refine Finset.sum_congr rfl fun w _ => ?_
        have hws : S (ekm (i, r)) w = (S w (ekm (i, r))).adjoint := by
          have hst := CStarMatrix.ext_iff.mpr hS_star (ekm (i, r)) w
          rw [CStarMatrix.star_apply, ContinuousLinearMap.star_eq_adjoint] at hst
          exact hst.symm
        rw [hws]
      have hNinner : ∀ i j : Fin k, ∀ r s : Fin m,
          ⟪ξ i r, (φ (star (a i r) * a j s)) (ψ (M i j) (ξ j s))⟫_ℂ =
            ∑ w : Fin (k * m),
              ⟪S w (ekm (i, r)) (ξ i r), S w (ekm (j, s)) (ψ (M i j) (ξ j s))⟫_ℂ := by
        intro i j r s
        rw [hNentry i j r s, sum_apply, inner_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]
      have hNsum : ∀ i j : Fin k,
          ∑ r : Fin m, ∑ s : Fin m,
            ⟪ξ i r, (φ (star (a i r) * a j s)) (ψ (M i j) (ξ j s))⟫_ℂ =
            ∑ w : Fin (k * m),
              ⟪∑ r : Fin m, S w (ekm (i, r)) (ξ i r),
                (ψ (M i j)) (∑ s : Fin m, S w (ekm (j, s)) (ξ j s))⟫_ℂ := by
        intro i j
        calc ∑ r : Fin m, ∑ s : Fin m, ⟪ξ i r, (φ (star (a i r) * a j s)) (ψ (M i j) (ξ j s))⟫_ℂ
            = ∑ r : Fin m, ∑ s : Fin m, ∑ w : Fin (k * m),
                ⟪S w (ekm (i, r)) (ξ i r), S w (ekm (j, s)) (ψ (M i j) (ξ j s))⟫_ℂ := by
              refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
                hNinner i j r s
          _ = ∑ r : Fin m, ∑ w : Fin (k * m), ∑ s : Fin m,
                ⟪S w (ekm (i, r)) (ξ i r), S w (ekm (j, s)) (ψ (M i j) (ξ j s))⟫_ℂ := by
              refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
          _ = ∑ w : Fin (k * m), ∑ r : Fin m, ∑ s : Fin m,
                ⟪S w (ekm (i, r)) (ξ i r), S w (ekm (j, s)) (ψ (M i j) (ξ j s))⟫_ℂ :=
              Finset.sum_comm
          _ = ∑ w : Fin (k * m),
                ⟪∑ r : Fin m, S w (ekm (i, r)) (ξ i r),
                  (ψ (M i j)) (∑ s : Fin m, S w (ekm (j, s)) (ξ j s))⟫_ℂ := by
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [sum_inner, map_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [inner_sum]
              refine Finset.sum_congr rfl fun s _ => ?_
              have hc := congrFun (congrArg DFunLike.coe (hS_comm i j w (ekm (j, s)))) (ξ j s)
              simp only [mul_apply_eq_comp] at hc
              rw [hc]
      calc ∑ i : Fin k, ∑ j : Fin k,
            ∑ r : Fin m, ∑ s : Fin m, ⟪ξ i r, (φ (star (a i r) * a j s)) (ψ (M i j) (ξ j s))⟫_ℂ
          = ∑ i : Fin k, ∑ j : Fin k, ∑ w : Fin (k * m),
              ⟪∑ r : Fin m, S w (ekm (i, r)) (ξ i r),
                (ψ (M i j)) (∑ s : Fin m, S w (ekm (j, s)) (ξ j s))⟫_ℂ := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hNsum i j
        _ = ∑ i : Fin k, ∑ w : Fin (k * m), ∑ j : Fin k,
              ⟪∑ r : Fin m, S w (ekm (i, r)) (ξ i r),
                (ψ (M i j)) (∑ s : Fin m, S w (ekm (j, s)) (ξ j s))⟫_ℂ := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ w : Fin (k * m), ∑ i : Fin k, ∑ j : Fin k,
              ⟪∑ r : Fin m, S w (ekm (i, r)) (ξ i r),
                (ψ (M i j)) (∑ s : Fin m, S w (ekm (j, s)) (ξ j s))⟫_ℂ :=
            Finset.sum_comm
    rw [hsum_eq]
    refine Finset.sum_nonneg fun w _ => ?_
    have hMψ := (cstarMatrix_clm_nonneg_iff (M.map ψ)).mp
      (ψ.map_cstarMatrix_nonneg M hM) (fun i => ∑ r : Fin m, S w (ekm (i, r)) (ξ i r))
    have hMmap : ∀ i j : Fin k, (M.map ψ) i j = ψ (M i j) := fun _ _ => rfl
    simp_rw [hMmap] at hMψ
    exact hMψ
  · have h0 : k = 0 ∨ m = 0 := Nat.mul_eq_zero.mp (Nat.eq_zero_of_not_pos hkm)
    rcases h0 with rfl | hm0
    · simp
    · have hx0 : ∀ i : Fin k, x i = 0 := fun i => by
        apply (ofPre φ).injective
        rw [hx_eq i, map_zero]
        refine Finset.sum_eq_zero fun r _ => ?_
        exact absurd r.2 (by omega)
      simp [hx0, Completion.coe_zero]

private noncomputable def commLiftCP (ψ : B →CP (H →L[ℂ] H))
    (hcomm : ∀ a b, φ a * ψ b = ψ b * φ a) :
    B →CP (StinespringSpace φ →L[ℂ] StinespringSpace φ) where
  toFun b := commLiftOp φ (ψ b) fun a => (hcomm a b).symm
  map_add' b₁ b₂ := by
    have hψ : ψ (b₁ + b₂) = ψ b₁ + ψ b₂ := map_add ψ b₁ b₂
    simp_rw [hψ]
    exact commLiftOp_add φ (ψ b₁) (ψ b₂) (fun a => (hcomm a b₁).symm)
      (fun a => (hcomm a b₂).symm) _
  map_smul' c b := by
    have hψ : ψ (c • b) = c • ψ b := map_smul ψ c b
    simp_rw [RingHom.id_apply, hψ]
    exact commLiftOp_smul φ c (ψ b) (fun a => (hcomm a b).symm) _
  map_cstarMatrix_nonneg' k M hM := by
    rw [cstarMatrix_clm_nonneg_iff]
    intro y
    have hpre_pos := commLiftCP_pre_nonneg φ ψ hcomm M hM
    have hstep : ∀ (l : ℕ) (hl : l ≤ k) (y : Fin k → StinespringSpace φ),
        (∀ i : Fin k, i.1 < l → ∃ x : PreStinespring φ, y i = x) →
        0 ≤ ∑ i : Fin k, ∑ j : Fin k,
          ⟪y i, commLiftOp φ (ψ (M i j)) (fun a => (hcomm a (M i j)).symm) (y j)⟫_ℂ := by
      intro l
      induction hrem : k - l generalizing l with
      | zero =>
        intro hl y hy
        have hlk : l = k := by omega
        subst l
        choose x hx using fun i : Fin k => hy i i.2
        have hxy : ∀ i : Fin k, y i = (x i : StinespringSpace φ) := hx
        simp_rw [hxy]
        exact hpre_pos x
      | succ d ih =>
        intro hl y hy
        have hlk : l < k := by omega
        let idx : Fin k := ⟨l, hlk⟩
        have hclosed : IsClosed {z : StinespringSpace φ |
            0 ≤ ∑ i : Fin k, ∑ j : Fin k,
              ⟪Function.update y idx z i,
                commLiftOp φ (ψ (M i j)) (fun a => (hcomm a (M i j)).symm)
                  (Function.update y idx z j)⟫_ℂ} := by
          have hcont : Continuous (fun z : StinespringSpace φ =>
              ∑ i : Fin k, ∑ j : Fin k,
                ⟪Function.update y idx z i,
                  commLiftOp φ (ψ (M i j)) (fun a => (hcomm a (M i j)).symm)
                    (Function.update y idx z j)⟫_ℂ) := by
            refine continuous_finsetSum Finset.univ fun i _ =>
              continuous_finsetSum Finset.univ fun j _ => ?_
            have hi : Continuous (fun z : StinespringSpace φ => Function.update y idx z i) := by
              by_cases hik : i = idx
              · simp [Function.update, hik]; exact continuous_id
              · simp [Function.update, hik]; exact continuous_const
            have hj : Continuous (fun z : StinespringSpace φ => Function.update y idx z j) := by
              by_cases hjk : j = idx
              · simp [Function.update, hjk]; exact continuous_id
              · simp [Function.update, hjk]; exact continuous_const
            exact hi.inner ((commLiftOp φ (ψ (M i j)) _).continuous.comp hj)
          exact isClosed_Ici.preimage hcont
        have hmem : y idx ∈ {z : StinespringSpace φ |
            0 ≤ ∑ i : Fin k, ∑ j : Fin k,
              ⟪Function.update y idx z i,
                commLiftOp φ (ψ (M i j)) (fun a => (hcomm a (M i j)).symm)
                  (Function.update y idx z j)⟫_ℂ} := by
          refine Completion.induction_on (y idx) hclosed ?_
          intro x
          refine ih (l + 1) (by omega) (by omega) (Function.update y idx (x : StinespringSpace φ)) ?_
          intro i hi
          by_cases hix : i = idx
          · exact ⟨x, by simp [Function.update, hix]⟩
          · have hilt : i.1 < l := by
              have : i.1 ≠ l := fun h => hix (Fin.ext h)
              omega
            obtain ⟨xi, hxi⟩ := hy i hilt
            exact ⟨xi, by simp [Function.update, hix, hxi]⟩
        simpa [Function.update_eq_self] using hmem
    exact hstep 0 (Nat.zero_le k) y (fun i hi => absurd hi (Nat.not_lt_zero _))

end CommutantLift

end OMA.Mo252765

open OMA.Mo252765

theorem OMA.solution : type_of% @OMA.S_mo_252765.main := by
  intro A B C H _ _ _ _ _ _ _ _ _ _ _ _ ιA ιB hmax φ ψ hcomm
  let K₁ := StinespringSpace φ
  let π₁ := stinespringRep φ
  let V₁ := stinespringV φ
  let ψtilde := commLiftCP φ ψ hcomm
  let K₂ := StinespringSpace ψtilde
  let π₂ := stinespringRep ψtilde
  let V₂ := stinespringV ψtilde
  let π₁tilde : A →⋆ₐ[ℂ] (K₂ →L[ℂ] K₂) :=
    { toFun := fun a => commLiftOp ψtilde (π₁ a) fun b => (commLiftOp_comm_rep φ (ψ b) _ a).symm
      map_one' := by
        ext z
        induction z using Completion.induction_on with
        | hp => apply isClosed_eq <;> fun_prop
        | ih z =>
          simp only [commLiftOp, ContinuousLinearMap.completion_apply_coe]
          congr 1
          obtain ⟨k, b, ξ, hx⟩ := tensor_exists_fin_sum (ofPre ψtilde z)
          apply (ofPre ψtilde).injective
          change (TensorProduct.map LinearMap.id ((π₁ 1 : K₁ →L[ℂ] K₁) : K₁ →ₗ[ℂ] K₁))
            (ofPre ψtilde z) = ofPre ψtilde z
          rw [hx, map_sum, map_one]
          refine Finset.sum_congr rfl fun i _ => by simp
      map_mul' := fun a₁ a₂ => by
        ext z
        induction z using Completion.induction_on with
        | hp => apply isClosed_eq <;> fun_prop
        | ih z =>
          simp only [commLiftOp, mul_apply_eq_comp, ContinuousLinearMap.completion_apply_coe]
          congr 1
          obtain ⟨k, b, ξ, hx⟩ := tensor_exists_fin_sum (ofPre ψtilde z)
          apply (ofPre ψtilde).injective
          change (TensorProduct.map LinearMap.id ((π₁ (a₁ * a₂) : K₁ →L[ℂ] K₁) : K₁ →ₗ[ℂ] K₁))
            (ofPre ψtilde z) =
            (TensorProduct.map LinearMap.id ((π₁ a₁ : K₁ →L[ℂ] K₁) : K₁ →ₗ[ℂ] K₁))
              ((TensorProduct.map LinearMap.id ((π₁ a₂ : K₁ →L[ℂ] K₁) : K₁ →ₗ[ℂ] K₁))
                (ofPre ψtilde z))
          rw [hx, map_sum, map_sum, map_sum, map_mul]
          refine Finset.sum_congr rfl fun i _ => by simp
      map_zero' := by
        ext z
        induction z using Completion.induction_on with
        | hp => apply isClosed_eq <;> fun_prop
        | ih z =>
          simp only [commLiftOp, zero_apply, ContinuousLinearMap.completion_apply_coe]
          congr 1
          obtain ⟨k, b, ξ, hx⟩ := tensor_exists_fin_sum (ofPre ψtilde z)
          apply (ofPre ψtilde).injective
          change (TensorProduct.map LinearMap.id ((π₁ 0 : K₁ →L[ℂ] K₁) : K₁ →ₗ[ℂ] K₁))
            (ofPre ψtilde z) = 0
          rw [hx, map_sum, map_zero]
          simp
      map_add' := fun a₁ a₂ => by
        ext z
        induction z using Completion.induction_on with
        | hp => apply isClosed_eq <;> fun_prop
        | ih z =>
          simp only [commLiftOp, add_apply, ContinuousLinearMap.completion_apply_coe]
          rw [← Completion.coe_add]
          congr 1
          obtain ⟨k, b, ξ, hx⟩ := tensor_exists_fin_sum (ofPre ψtilde z)
          apply (ofPre ψtilde).injective
          change (TensorProduct.map LinearMap.id ((π₁ (a₁ + a₂) : K₁ →L[ℂ] K₁) : K₁ →ₗ[ℂ] K₁))
            (ofPre ψtilde z) =
            (TensorProduct.map LinearMap.id ((π₁ a₁ : K₁ →L[ℂ] K₁) : K₁ →ₗ[ℂ] K₁)) (ofPre ψtilde z) +
            (TensorProduct.map LinearMap.id ((π₁ a₂ : K₁ →L[ℂ] K₁) : K₁ →ₗ[ℂ] K₁)) (ofPre ψtilde z)
          rw [hx, map_sum, map_sum, map_sum, map_add, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by simp [tmul_add]
      commutes' := fun c => by
        ext z
        induction z using Completion.induction_on with
        | hp => apply isClosed_eq <;> fun_prop
        | ih z =>
          have hsm : commLiftPre ψtilde (π₁ (algebraMap ℂ A c))
              (fun b => (commLiftOp_comm_rep φ (ψ b) _ (algebraMap ℂ A c)).symm) z = c • z := by
            obtain ⟨k, b, ξ, hx⟩ := tensor_exists_fin_sum (ofPre ψtilde z)
            apply (ofPre ψtilde).injective
            change (TensorProduct.map LinearMap.id
              ((π₁ (algebraMap ℂ A c) : K₁ →L[ℂ] K₁) : K₁ →ₗ[ℂ] K₁)) (ofPre ψtilde z) =
              c • ofPre ψtilde z
            rw [hx, map_sum, Finset.smul_sum, AlgHomClass.commutes]
            refine Finset.sum_congr rfl fun i _ => by
              simp [Algebra.algebraMap_eq_smul_one, tmul_smul]
          simp only [commLiftOp, ContinuousLinearMap.completion_apply_coe]
          rw [Algebra.algebraMap_eq_smul_one (A := K₂ →L[ℂ] K₂), smul_apply,
            one_apply_eq_self, hsm, Completion.coe_smul]
      map_star' := fun a => by
        rw [ContinuousLinearMap.star_eq_adjoint]
        refine (ContinuousLinearMap.eq_adjoint_iff
          (commLiftPre ψtilde (π₁ (star a))
            (fun b => (commLiftOp_comm_rep φ (ψ b) _ (star a)).symm)).completion
          (commLiftPre ψtilde (π₁ a)
            (fun b => (commLiftOp_comm_rep φ (ψ b) _ a).symm)).completion).mpr fun x y => ?_
        induction x, y using Completion.induction_on₂ with
        | hp => apply isClosed_eq <;> fun_prop
        | ih x y =>
          simp only [ContinuousLinearMap.completion_apply_coe, Completion.inner_coe,
            preStinespring_inner_def]
          obtain ⟨k₁, b₁, ξ₁, hx⟩ := tensor_exists_fin_sum (ofPre ψtilde x)
          obtain ⟨k₂, b₂, ξ₂, hy⟩ := tensor_exists_fin_sum (ofPre ψtilde y)
          have hl : ofPre ψtilde (commLiftPre ψtilde (π₁ (star a))
              (fun b => (commLiftOp_comm_rep φ (ψ b) _ (star a)).symm) x) =
              ∑ i : Fin k₁, b₁ i ⊗ₜ[ℂ] (π₁ (star a)) (ξ₁ i) := by
            change (TensorProduct.map LinearMap.id ((π₁ (star a) : K₁ →L[ℂ] K₁) : K₁ →ₗ[ℂ] K₁))
              (ofPre ψtilde x) = _
            rw [hx, map_sum]; refine Finset.sum_congr rfl fun i _ => by simp
          have hr : ofPre ψtilde (commLiftPre ψtilde (π₁ a)
              (fun b => (commLiftOp_comm_rep φ (ψ b) _ a).symm) y) =
              ∑ j : Fin k₂, b₂ j ⊗ₜ[ℂ] (π₁ a) (ξ₂ j) := by
            change (TensorProduct.map LinearMap.id ((π₁ a : K₁ →L[ℂ] K₁) : K₁ →ₗ[ℂ] K₁))
              (ofPre ψtilde y) = _
            rw [hy, map_sum]; refine Finset.sum_congr rfl fun j _ => by simp
          rw [hl, hr, hx, hy, stinespringInner_sum_left, stinespringInner_sum_left]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [stinespringInner_sum_right, stinespringInner_sum_right]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [stinespringInner_tmul, stinespringInner_tmul]
          have hstar : π₁ (star a) = (π₁ a).adjoint := by
            rw [← ContinuousLinearMap.star_eq_adjoint, map_star]
          rw [hstar, ContinuousLinearMap.adjoint_inner_left]
          have hcomm_b := congrFun (congrArg DFunLike.coe
            (commLiftOp_comm_rep φ (ψ (star (b₁ i) * b₂ j))
              (fun a' => (hcomm a' (star (b₁ i) * b₂ j)).symm) a)) (ξ₂ j)
          simp only [mul_apply_eq_comp] at hcomm_b
          change ψtilde (star (b₁ i) * b₂ j) ((π₁ a) (ξ₂ j)) =
            (π₁ a) (ψtilde (star (b₁ i) * b₂ j) (ξ₂ j)) at hcomm_b
          change ⟪ξ₁ i, (π₁ a) (ψtilde (star (b₁ i) * b₂ j) (ξ₂ j))⟫_ℂ =
            ⟪ξ₁ i, ψtilde (star (b₁ i) * b₂ j) ((π₁ a) (ξ₂ j))⟫_ℂ
          rw [← hcomm_b] }
  have hrep_comm : ∀ a b, π₁tilde a * π₂ b = π₂ b * π₁tilde a := fun a b =>
    commLiftOp_comm_rep ψtilde (π₁ a) (fun b' => (commLiftOp_comm_rep φ (ψ b') _ a).symm) b
  obtain ⟨PiMap, hPiMap⟩ := hmax.2.2 K₂ π₁tilde π₂ hrep_comm
  let V : H →L[ℂ] K₂ := V₂.comp V₁
  let Φ : C →CP (H →L[ℂ] H) :=
    { toFun := fun c => (conjCP V) (PiMap c)
      map_add' := fun c₁ c₂ => by simp [map_add]
      map_smul' := fun r c => by simp [map_smul]
      map_cstarMatrix_nonneg' := fun k M hM =>
        CompletelyPositiveMapClass.map_cstarMatrix_nonneg' (conjCP V) k (M.map PiMap)
          (CompletelyPositiveMapClass.map_cstarMatrix_nonneg' PiMap k M hM) }
  refine ⟨Φ, fun a b => ?_⟩
  change V.adjoint ∘L PiMap (ιA a * ιB b) ∘L V = φ a * ψ b
  rw [hPiMap a b]
  have hVadj : V.adjoint = V₁.adjoint ∘L V₂.adjoint := ContinuousLinearMap.adjoint_comp V₂ V₁
  rw [hVadj]
  have hmid : V₂.adjoint ∘L (π₁tilde a * π₂ b) ∘L V₂ = π₁ a * ψtilde b :=
    commLiftOp_sandwich ψtilde (π₁ a) _ b
  have hassoc : (V₁.adjoint ∘L V₂.adjoint) ∘L (π₁tilde a * π₂ b) ∘L (V₂ ∘L V₁) =
      V₁.adjoint ∘L (V₂.adjoint ∘L (π₁tilde a * π₂ b) ∘L V₂) ∘L V₁ := by
    ext x; rfl
  rw [hassoc, hmid]
  have hbot : V₁.adjoint ∘L (π₁ a * ψtilde b) ∘L V₁ =
      V₁.adjoint ∘L (ψtilde b * π₁ a) ∘L V₁ := by
    have hc : ψtilde b * π₁ a = π₁ a * ψtilde b := commLiftOp_comm_rep φ (ψ b) _ a
    rw [hc]
  rw [hbot]
  have hfinal := commLiftOp_sandwich φ (ψ b) (fun a' => (hcomm a' b).symm) a
  change V₁.adjoint ∘L (ψtilde b * π₁ a) ∘L V₁ = ψ b * φ a at hfinal
  rw [hfinal, hcomm a b]
