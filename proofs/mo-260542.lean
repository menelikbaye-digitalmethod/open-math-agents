import OMAStatements.S_mo_260542

/-!
# Full free product of B(H_i) (MathOverflow #260542)

Proves that any unital complex `*-algebra` `A` with the universal property of `M₂(ℂ) *_ℂ M₂(ℂ)`
is not `*-isomorphic` to `B(K)` (`K →L[ℂ] K`) for any complex Hilbert space `K`:

1. Using the universal property, choose `ρ₁ : A →⋆ₐ[ℂ] M₂(ℂ)` extending `(id, id)` and
   `ρ₂ : A →⋆ₐ[ℂ] M₂(ℂ)` extending `(id, conjSwap)`. Then `z := ι₁ E₀₀ - ι₂ E₀₀` satisfies
   `ρ₁ z = 0` and `ρ₂ z ≠ 0`, so `z ≠ 0`.
2. Assuming `e : A ≃⋆ₐ[ℂ] (K →L[ℂ] K)`, `ψ := ρ₁ ∘ e⁻¹` has nonzero kernel element `e z`.
3. If `K` is finite-dimensional, `K →L[ℂ] K ≃ₐ[ℂ] M_d(ℂ)` is simple, forcing `ψ` to be injective,
   contradicting `ψ (e z) = 0` and `e z ≠ 0`.
4. If `K` is infinite-dimensional, a Hilbert basis `w` of `K` is infinite, yielding `w ⊕ w ≃ w`
   and two shift isometries `S₁, S₂ : K →L[ℂ] K` with `S₁* S₁ = 1`, `S₂* S₂ = 1`, and
   `S₁ S₁* + S₂ S₂* = 1`. Applying `ψ` and taking the matrix trace in `M₂(ℂ)` yields `2 = 4`.
-/

open scoped ENNReal
open OMA.S_mo_260542

noncomputable section

private def shiftFn {w : Type*} (σ : w ⊕ w ≃ w) (inrFlag : Bool) (f : lp (fun _ : w => ℂ) 2) :
    w → ℂ :=
  fun j => match σ.symm j with
    | Sum.inl i => if inrFlag then 0 else f i
    | Sum.inr i => if inrFlag then f i else 0

private lemma memℓp_shift {w : Type*} (σ : w ⊕ w ≃ w) (inrFlag : Bool) (f : lp (fun _ : w => ℂ) 2) :
    Memℓp (shiftFn σ inrFlag f) 2 := by
  rw [memℓp_gen_iff (by norm_num), ← σ.summable_iff]
  have hf : Summable (fun i => ‖f i‖ ^ (2 : ℕ)) := by
    simpa using (lp.memℓp f).summable (by norm_num)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have h1 : HasSum (fun i => ‖f i‖ ^ (2 : ℕ)) (∑' i, ‖f i‖ ^ (2 : ℕ)) := hf.hasSum
  have h0 : HasSum (fun _ : w => (0 : ℝ)) 0 := hasSum_zero
  cases inrFlag
  · exact (HasSum.sum (a := ∑' i, ‖f i‖ ^ (2 : ℕ)) (b := 0)
      (by convert h1 using 1; ext i; simp [shiftFn])
      (by convert h0 using 1; ext i; simp [shiftFn])).summable
  · exact (HasSum.sum (a := 0) (b := ∑' i, ‖f i‖ ^ (2 : ℕ))
      (by convert h0 using 1; ext i; simp [shiftFn])
      (by convert h1 using 1; ext i; simp [shiftFn])).summable

private def lpShift {w : Type*} (σ : w ⊕ w ≃ w) (inrFlag : Bool) :
    lp (fun _ : w => ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : w => ℂ) 2 where
  toFun f := ⟨shiftFn σ inrFlag f, memℓp_shift σ inrFlag f⟩
  map_add' f g := by
    ext j
    change shiftFn σ inrFlag (f + g) j = shiftFn σ inrFlag f j + shiftFn σ inrFlag g j
    cases h : σ.symm j <;> cases inrFlag <;> simp [shiftFn, h]
  map_smul' c f := by
    ext j
    change shiftFn σ inrFlag (c • f) j = c • shiftFn σ inrFlag f j
    cases h : σ.symm j <;> cases inrFlag <;> simp [shiftFn, h]
  norm_map' f := by
    let g : lp (fun _ : w => ℂ) 2 := ⟨shiftFn σ inrFlag f, memℓp_shift σ inrFlag f⟩
    change ‖g‖ = ‖f‖
    have h1 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) g
    have h2 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
    have hf : Summable (fun i => ‖f i‖ ^ (2 : ℕ)) := by
      simpa using (lp.memℓp f).summable (by norm_num)
    have hsq : ‖g‖ ^ (2 : ℕ) = ‖f‖ ^ (2 : ℕ) := by
      rw [h1, h2, ← σ.tsum_eq]
      rw [Summable.tsum_sum]
      · cases inrFlag <;> simp [g, shiftFn]
      · cases inrFlag <;> simp [g, shiftFn, Function.comp_def, hf]
      · cases inrFlag <;> simp [g, shiftFn, Function.comp_def, hf]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private def unshiftFn {w : Type*} (σ : w ⊕ w ≃ w) (inrFlag : Bool) (f : lp (fun _ : w => ℂ) 2) :
    w → ℂ :=
  fun i => f (σ (if inrFlag then Sum.inr i else Sum.inl i))

private lemma memℓp_unshift {w : Type*} (σ : w ⊕ w ≃ w) (inrFlag : Bool) (f : lp (fun _ : w => ℂ) 2) :
    Memℓp (unshiftFn σ inrFlag f) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have hf : Summable (fun j => ‖f j‖ ^ (2 : ℝ≥0∞).toReal) := (lp.memℓp f).summable (by norm_num)
  refine hf.comp_injective ?_
  cases inrFlag
  · exact σ.injective.comp Sum.inl_injective
  · exact σ.injective.comp Sum.inr_injective

private lemma lpUnshift_norm_le {w : Type*} (σ : w ⊕ w ≃ w) (inrFlag : Bool)
    (f : lp (fun _ : w => ℂ) 2) :
    ‖(⟨unshiftFn σ inrFlag f, memℓp_unshift σ inrFlag f⟩ : lp (fun _ : w => ℂ) 2)‖ ≤ ‖f‖ := by
  let g : lp (fun _ : w => ℂ) 2 := ⟨unshiftFn σ inrFlag f, memℓp_unshift σ inrFlag f⟩
  change ‖g‖ ≤ ‖f‖
  have h1 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) g
  have h2 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
  have hf : Summable (fun j => ‖f j‖ ^ (2 : ℕ)) := by
    simpa using (lp.memℓp f).summable (by norm_num)
  have hle : ‖g‖ ^ (2 : ℕ) ≤ ‖f‖ ^ (2 : ℕ) := by
    rw [h1, h2]
    conv_rhs => rw [← σ.tsum_eq]
    rw [Summable.tsum_sum]
    · cases inrFlag
      · simp only [g, unshiftFn, Bool.false_eq_true, ↓reduceIte, le_add_iff_nonneg_right]
        exact tsum_nonneg (fun _ => by positivity)
      · simp only [g, unshiftFn, ↓reduceIte, le_add_iff_nonneg_left]
        exact tsum_nonneg (fun _ => by positivity)
    · exact hf.comp_injective (σ.injective.comp Sum.inl_injective)
    · exact hf.comp_injective (σ.injective.comp Sum.inr_injective)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle

private def lpUnshift {w : Type*} (σ : w ⊕ w ≃ w) (inrFlag : Bool) :
    lp (fun _ : w => ℂ) 2 →L[ℂ] lp (fun _ : w => ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨unshiftFn σ inrFlag f, memℓp_unshift σ inrFlag f⟩
      map_add' := fun f g => by ext i; rfl
      map_smul' := fun c f => by ext i; rfl }
    1
    (fun f => by simpa using lpUnshift_norm_le σ inrFlag f)

private lemma lpShift_adjoint {w : Type*} (σ : w ⊕ w ≃ w) (b : Bool) :
    lpUnshift σ b = ContinuousLinearMap.adjoint (lpShift σ b).toContinuousLinearMap := by
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simp only [lp.inner_eq_tsum]
  conv_rhs => rw [← σ.tsum_eq]
  have hs : Summable fun j => inner ℂ (x j) (((lpShift σ b).toContinuousLinearMap y) j) :=
    lp.summable_inner x ((lpShift σ b).toContinuousLinearMap y)
  have hs' := (σ.summable_iff).2 hs
  rw [Summable.tsum_sum (f := fun c => inner ℂ (x (σ c)) (((lpShift σ b).toContinuousLinearMap y) (σ c)))
    (hs'.comp_injective Sum.inl_injective) (hs'.comp_injective Sum.inr_injective)]
  cases b <;> simp [lpUnshift, lpShift, shiftFn, unshiftFn]

private lemma lpShift_sum_proj {w : Type*} (σ : w ⊕ w ≃ w) :
    (lpShift σ false).toContinuousLinearMap * lpUnshift σ false +
      (lpShift σ true).toContinuousLinearMap * lpUnshift σ true = 1 := by
  ext f j
  change shiftFn σ false _ j + shiftFn σ true _ j = f j
  cases h : σ.symm j with
  | inl a =>
    have ha : σ (Sum.inl a) = j := by rw [← h, σ.apply_symm_apply]
    simp [shiftFn, unshiftFn, lpUnshift, h, ha]
  | inr a =>
    have ha : σ (Sum.inr a) = j := by rw [← h, σ.apply_symm_apply]
    simp [shiftFn, unshiftFn, lpUnshift, h, ha]

private def conjSwap : M2 →⋆ₐ[ℂ] M2 :=
  let U : M2 := !![0, 1; 1, 0]
  have hUU : U * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two]
  have hUstar : star U = U := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U]
  { toFun := fun X => U * X * U
    map_one' := by simp [hUU]
    map_mul' := fun X Y => by
      calc U * (X * Y) * U = U * X * (U * U) * Y * U := by simp [hUU, mul_assoc]
        _ = (U * X * U) * (U * Y * U) := by simp [mul_assoc]
    map_zero' := by simp
    map_add' := fun X Y => by simp [mul_add, add_mul]
    commutes' := fun c => by
      rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, hUU]
    map_star' := fun X => by simp [mul_assoc, hUstar] }

private lemma matrix_algHom_injective {d : ℕ} (f : Matrix (Fin d) (Fin d) ℂ →ₐ[ℂ] M2)
    (X : Matrix (Fin d) (Fin d) ℂ) (hfX : f X = 0) : X = 0 := by
  by_contra hX
  have hex : ∃ k l, X k l ≠ 0 := by
    by_contra h
    push Not at h
    exact hX (Matrix.ext h)
  obtain ⟨k, l, hkl⟩ := hex
  have hsum : (∑ i : Fin d, Matrix.single i k (1 : ℂ) * X * Matrix.single l i (1 : ℂ)) =
      X k l • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    ext a c
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    have hterm : ∀ i : Fin d, (Matrix.single i k (1 : ℂ) * X * Matrix.single l i (1 : ℂ)) a c =
        if a = i ∧ c = i then X k l else 0 := by
      intro i
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one, mul_zero, ite_mul,
        one_mul, zero_mul]
      by_cases ha : a = i <;> by_cases hc : c = i <;> simp [ha, hc, eq_comm]
    simp_rw [hterm]
    by_cases hac : a = c
    · subst hac; simp
    · have : ∀ i : Fin d, ¬ (a = i ∧ c = i) := fun i ⟨h1, h2⟩ => hac (h1.trans h2.symm)
      simp [hac, this]
  have h0 : f (X k l • (1 : Matrix (Fin d) (Fin d) ℂ)) = 0 := by
    rw [← hsum, map_sum]
    simp only [map_mul, hfX, mul_zero, zero_mul, Finset.sum_const_zero]
  rw [map_smul, map_one] at h0
  have h00 := congrArg (fun M : M2 => M 0 0) h0
  simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one,
    Matrix.zero_apply] at h00
  exact hkl h00

end

theorem OMA.solution : type_of% @OMA.S_mo_260542.main := by
  intro A K _ _ _ _ _ _ _ ι₁ ι₂ huniv ⟨e⟩
  obtain ⟨ρ₁, hρ₁₁, hρ₁₂⟩ := huniv (StarAlgHom.id ℂ M2) (StarAlgHom.id ℂ M2)
  obtain ⟨ρ₂, hρ₂₁, hρ₂₂⟩ := huniv (StarAlgHom.id ℂ M2) conjSwap
  let E₀₀ : M2 := !![1, 0; 0, 0]
  let z : A := ι₁ E₀₀ - ι₂ E₀₀
  have hρ₁z : ρ₁ z = 0 := by
    simp [z, map_sub, ← StarAlgHom.comp_apply, hρ₁₁, hρ₁₂]
  have hz0 : z ≠ 0 := by
    intro hz
    have h0 : ρ₂ z = 0 := by rw [hz, map_zero]
    have hval : ρ₂ z = E₀₀ - conjSwap E₀₀ := by
      simp [z, map_sub, ← StarAlgHom.comp_apply, hρ₂₁, hρ₂₂]
    rw [h0] at hval
    have h00 := congrArg (fun M : M2 => M 0 0) hval
    norm_num [E₀₀, conjSwap, Matrix.mul_apply, Fin.sum_univ_two] at h00
  let ψ : (K →L[ℂ] K) →⋆ₐ[ℂ] M2 := ρ₁.comp e.symm.toStarAlgHom
  have hψez : ψ (e z) = 0 := by
    simp [ψ, hρ₁z]
  have hez0 : e z ≠ 0 := by
    intro h
    exact hz0 (e.injective (by simpa using h))
  by_cases hfin : FiniteDimensional ℂ K
  · let b := Module.finBasis ℂ K
    let toCLM : (K →ₗ[ℂ] K) →ₐ[ℂ] (K →L[ℂ] K) :=
      { toFun := LinearMap.toContinuousLinearMap
        map_one' := ContinuousLinearMap.ext fun _ => rfl
        map_mul' := fun _ _ => ContinuousLinearMap.ext fun _ => rfl
        map_zero' := ContinuousLinearMap.ext fun _ => rfl
        map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => rfl
        commutes' := fun _ => ContinuousLinearMap.ext fun _ => rfl }
    let ψ' : Matrix (Fin (Module.finrank ℂ K)) (Fin (Module.finrank ℂ K)) ℂ →ₐ[ℂ] M2 :=
      ψ.toAlgHom.comp (toCLM.comp (LinearMap.toMatrixAlgEquiv b).symm.toAlgHom)
    let X := LinearMap.toMatrixAlgEquiv b (e z).toLinearMap
    have hX : ψ' X = 0 := by
      have heq1 : (LinearMap.toMatrixAlgEquiv b).symm X = (e z).toLinearMap :=
        (LinearMap.toMatrixAlgEquiv b).symm_apply_apply _
      have heq : toCLM ((LinearMap.toMatrixAlgEquiv b).symm X) = e z := by
        rw [heq1]
        exact ContinuousLinearMap.ext fun _ => rfl
      change ψ (toCLM ((LinearMap.toMatrixAlgEquiv b).symm X)) = 0
      rw [heq, hψez]
    have hX0 : X = 0 := matrix_algHom_injective ψ' X hX
    have heq0 : (e z).toLinearMap = 0 := (LinearMap.toMatrixAlgEquiv b).injective (by simpa [X] using hX0)
    exact hez0 (ContinuousLinearMap.ext fun x => congrArg (fun f : K →ₗ[ℂ] K => f x) heq0)
  · obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ K
    have hw : Infinite w := by
      rw [← not_finite_iff_infinite]
      intro hfw
      let coeLin : lp (fun _ : w => ℂ) 2 →ₗ[ℂ] (w → ℂ) :=
        { toFun := fun f => f
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hinj : Function.Injective coeLin := fun f g h => Subtype.ext h
      have hflp : Module.Finite ℂ (lp (fun _ : w => ℂ) 2) :=
        Module.Finite.of_injective coeLin hinj
      exact hfin (Module.Finite.equiv b.repr.symm.toLinearEquiv)
    have hcard : Cardinal.mk (w ⊕ w) = Cardinal.mk w := by
      simp [Cardinal.mk_sum, Cardinal.add_eq_self (Cardinal.aleph0_le_mk_iff.mpr hw)]
    obtain ⟨σ⟩ := Cardinal.eq.mp hcard
    let L₁ : K →ₗᵢ[ℂ] K := b.repr.symm.toLinearIsometry.comp ((lpShift σ false).comp b.repr.toLinearIsometry)
    let L₂ : K →ₗᵢ[ℂ] K := b.repr.symm.toLinearIsometry.comp ((lpShift σ true).comp b.repr.toLinearIsometry)
    let S₁ : K →L[ℂ] K := L₁.toContinuousLinearMap
    let S₂ : K →L[ℂ] K := L₂.toContinuousLinearMap
    have hS₁ : star S₁ * S₁ = 1 := LinearIsometry.adjoint_comp_self L₁
    have hS₂ : star S₂ * S₂ = 1 := LinearIsometry.adjoint_comp_self L₂
    have hsum : S₁ * star S₁ + S₂ * star S₂ = 1 := by
      let U : K →L[ℂ] lp (fun _ : w => ℂ) 2 := ↑↑b.repr
      let U' : lp (fun _ : w => ℂ) 2 →L[ℂ] K := ↑↑b.repr.symm
      have hUadj : ContinuousLinearMap.adjoint U = U' := LinearIsometryEquiv.adjoint_eq_symm b.repr
      have hU'adj : ContinuousLinearMap.adjoint U' = U := by
        rw [← hUadj, ContinuousLinearMap.adjoint_adjoint]
      have hUU' : U.comp U' = ContinuousLinearMap.id ℂ _ := by
        ext x; simp [U, U']
      have hU'U : U'.comp U = ContinuousLinearMap.id ℂ K := by
        ext x; simp [U, U']
      have h1 : S₁ = U'.comp ((lpShift σ false).toContinuousLinearMap.comp U) := rfl
      have h2 : S₂ = U'.comp ((lpShift σ true).toContinuousLinearMap.comp U) := rfl
      have ha1 : star S₁ = U'.comp ((lpUnshift σ false).comp U) := by
        change ContinuousLinearMap.adjoint S₁ = _
        rw [h1, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hUadj, hU'adj,
          ← lpShift_adjoint, ContinuousLinearMap.comp_assoc]
      have ha2 : star S₂ = U'.comp ((lpUnshift σ true).comp U) := by
        change ContinuousLinearMap.adjoint S₂ = _
        rw [h2, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hUadj, hU'adj,
          ← lpShift_adjoint, ContinuousLinearMap.comp_assoc]
      have hcomp_add :
          S₁ * star S₁ + S₂ * star S₂ =
            U'.comp (((lpShift σ false).toContinuousLinearMap * lpUnshift σ false +
              (lpShift σ true).toContinuousLinearMap * lpUnshift σ true).comp U) := by
        ext x
        change S₁ (star S₁ x) + S₂ (star S₂ x) = _
        rw [ha1, ha2, h1, h2]
        have hx1 : U (U' (lpUnshift σ false (U x))) = lpUnshift σ false (U x) := by
          simpa using DFunLike.congr_fun hUU' (lpUnshift σ false (U x))
        have hx2 : U (U' (lpUnshift σ true (U x))) = lpUnshift σ true (U x) := by
          simpa using DFunLike.congr_fun hUU' (lpUnshift σ true (U x))
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hx1, hx2,
          add_apply, map_add]
      rw [hcomp_add, lpShift_sum_proj, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, hU'U]
      rfl
    have ht1 : (ψ S₁ * star (ψ S₁)).trace = (1 : M2).trace := by
      rw [Matrix.trace_mul_comm, ← map_star, ← map_mul, hS₁, map_one]
    have ht2 : (ψ S₂ * star (ψ S₂)).trace = (1 : M2).trace := by
      rw [Matrix.trace_mul_comm, ← map_star, ← map_mul, hS₂, map_one]
    have htr : (1 : M2).trace = (1 : M2).trace + (1 : M2).trace := by
      calc (1 : M2).trace = (ψ (S₁ * star S₁ + S₂ * star S₂)).trace := by rw [hsum, map_one]
        _ = (ψ S₁ * star (ψ S₁) + ψ S₂ * star (ψ S₂)).trace := by
          simp only [map_add, map_mul, map_star]
        _ = (1 : M2).trace + (1 : M2).trace := by rw [Matrix.trace_add, ht1, ht2]
    have htr1 : (1 : M2).trace = 2 := by simp [Matrix.trace]
    rw [htr1] at htr
    norm_num at htr
