import OMAStatements.S_mo_396568

open scoped TensorProduct PowerSeries Pointwise

namespace OMA.S_mo_396568

open PowerSeries

noncomputable section

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

local instance : Module k⟦X⟧ A⟦X⟧ := seriesModule k A

private theorem series_smul (g : k⟦X⟧) (p : A⟦X⟧) :
    g • p = PowerSeries.map (algebraMap k A) g * p :=
  rfl

local instance : IsScalarTower k k⟦X⟧ A⟦X⟧ where
  smul_assoc c g p := by
    rw [PowerSeries.smul_eq_C_mul, series_smul]
    rw [map_mul, PowerSeries.map_C, mul_assoc, ← PowerSeries.algebraMap_apply, ← Algebra.smul_def]
    rfl

private def constantSeries : A →ₗ[k] A⟦X⟧ where
  toFun := C
  map_add' := map_add C
  map_smul' c a := by
    rw [Algebra.smul_def, Algebra.smul_def, PowerSeries.algebraMap_apply, map_mul]
    rfl

/-- The canonical map from the algebraic tensor to coefficient series. -/
private def tensorToSeries : k⟦X⟧ ⊗[k] A →ₗ[k⟦X⟧] A⟦X⟧ :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun g => g • constantSeries
      map_add' := fun g h => add_smul g h constantSeries
      map_smul' := fun c g => smul_assoc c g constantSeries }

private theorem coeff_tensorToSeries_tmul (j : ℕ) (g : k⟦X⟧) (a : A) :
    coeff j (tensorToSeries (g ⊗ₜ[k] a)) = coeff j g • a := by
  change coeff j (g • C a) = _
  rw [series_smul, coeff_mul_C, coeff_map, Algebra.smul_def]

private abbrev variableIdeal (k : Type*) [CommRing k] : Ideal k⟦X⟧ :=
  Ideal.span {PowerSeries.X}

private theorem mem_pow_variableIdeal {M : Type*} [AddCommGroup M] [Module k⟦X⟧ M]
    (n : ℕ) (x : M) :
    x ∈ (variableIdeal k ^ n • ⊤ : Submodule k⟦X⟧ M) ↔
      ∃ y : M, (PowerSeries.X : k⟦X⟧) ^ n • y = x := by
  unfold variableIdeal
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and]

/-- Divisibility by the variable to the nth power is vanishing below degree n. -/
private theorem series_mem_iff (n : ℕ) (p : A⟦X⟧) :
    p ∈ (variableIdeal k ^ n • ⊤ : Submodule k⟦X⟧ A⟦X⟧) ↔
      ∀ j < n, coeff j p = 0 := by
  rw [mem_pow_variableIdeal]
  constructor
  · rintro ⟨q, rfl⟩ j hj
    simp [series_smul, map_pow, PowerSeries.map_X, coeff_X_pow_mul', Nat.not_le.mpr hj]
  · intro hp
    refine ⟨PowerSeries.mk (fun j => coeff (j + n) p), ?_⟩
    have ht : trunc n p = 0 := by
      ext j
      rw [coeff_trunc]
      split_ifs with hj
      · simpa using hp j hj
      · simp
    simpa [series_smul, map_pow, PowerSeries.map_X, ht] using
      (eq_X_pow_mul_shift_add_trunc n p).symm

/-- The first n coefficients, lifted to a finite sum in the algebraic tensor. -/
private def liftTrunc (n : ℕ) (p : A⟦X⟧) : k⟦X⟧ ⊗[k] A :=
  ∑ j ∈ Finset.range n, ((PowerSeries.X : k⟦X⟧) ^ j) ⊗ₜ[k] (coeff j p)

private theorem liftTrunc_add (n : ℕ) (p q : A⟦X⟧) :
    liftTrunc (k := k) n (p + q) = liftTrunc n p + liftTrunc n q := by
  simp [liftTrunc, TensorProduct.tmul_add, Finset.sum_add_distrib]

private theorem coeff_tensorToSeries_liftTrunc (n j : ℕ) (hj : j < n) (p : A⟦X⟧) :
    coeff j (tensorToSeries (liftTrunc (k := k) n p)) = coeff j p := by
  simp only [liftTrunc, map_sum, coeff_tensorToSeries_tmul]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]

private theorem liftTrunc_tensorToSeries_tmul (n : ℕ) (g : k⟦X⟧) (a : A) :
    liftTrunc n (tensorToSeries (g ⊗ₜ[k] a)) = (↑(trunc n g) : k⟦X⟧) ⊗ₜ[k] a := by
  unfold liftTrunc
  rw [PowerSeries.trunc_apply, Nat.Ico_zero_eq_range,
    ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_tensorToSeries_tmul, ← TensorProduct.smul_tmul,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_monomial,
    PowerSeries.monomial_eq_C_mul_X_pow, PowerSeries.smul_eq_C_mul]

private theorem tensor_sub_liftTrunc_mem (n : ℕ) (u : k⟦X⟧ ⊗[k] A) :
    u - liftTrunc n (tensorToSeries u) ∈
      (variableIdeal k ^ n • ⊤ : Submodule k⟦X⟧ (k⟦X⟧ ⊗[k] A)) := by
  induction u using TensorProduct.induction_on with
  | zero => simp [liftTrunc]
  | tmul g a =>
    rw [liftTrunc_tensorToSeries_tmul, ← TensorProduct.sub_tmul, mem_pow_variableIdeal]
    refine ⟨PowerSeries.mk (fun j => coeff (j + n) g) ⊗ₜ[k] a, ?_⟩
    rw [TensorProduct.smul_tmul', smul_eq_mul, ← sub_eq_of_eq_add (eq_X_pow_mul_shift_add_trunc n g)]
  | add u v hu hv =>
    rw [map_add, liftTrunc_add, add_sub_add_comm]
    exact Submodule.add_mem _ hu hv

private theorem tensor_mem_of_coeff_zero (n : ℕ) (u : k⟦X⟧ ⊗[k] A)
    (h : ∀ j < n, coeff j (tensorToSeries u) = 0) :
    u ∈ (variableIdeal k ^ n • ⊤ : Submodule k⟦X⟧ (k⟦X⟧ ⊗[k] A)) := by
  have hz : liftTrunc (k := k) n (tensorToSeries u) = 0 := by
    unfold liftTrunc
    exact Finset.sum_eq_zero fun j hj => by
      rw [h j (Finset.mem_range.mp hj), TensorProduct.tmul_zero]
  simpa only [hz, sub_zero] using tensor_sub_liftTrunc_mem n u

private theorem reduce_tensorToSeries_injective (n : ℕ) :
    Function.Injective
      ((tensorToSeries : k⟦X⟧ ⊗[k] A →ₗ[k⟦X⟧] A⟦X⟧).reduceModIdeal (variableIdeal k ^ n)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [LinearMap.reduceModIdeal_apply, Submodule.Quotient.mk_eq_zero, series_mem_iff] at hx
  rw [Submodule.Quotient.mk_eq_zero]
  exact tensor_mem_of_coeff_zero n u hx

private theorem completion_tensorToSeries_bijective :
    Function.Bijective (AdicCompletion.map (variableIdeal k)
      (tensorToSeries : k⟦X⟧ ⊗[k] A →ₗ[k⟦X⟧] A⟦X⟧)) := by
  constructor
  · intro x y h
    apply AdicCompletion.ext
    intro n
    apply reduce_tensorToSeries_injective (A := A) n
    exact congrArg (fun z : AdicCompletion (variableIdeal k) A⟦X⟧ => z.val n) h
  · apply AdicCompletion.map_surjective_of_mkQ_comp_surjective
    intro x
    obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ x
    use liftTrunc 1 p
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq, ← pow_one (variableIdeal k), series_mem_iff]
    intro j hj
    simp [coeff_tensorToSeries_liftTrunc 1 j hj]

private theorem series_isAdicComplete : IsAdicComplete (variableIdeal k) A⟦X⟧ where
  haus' p hp := by
    apply PowerSeries.ext
    intro j
    simpa using (series_mem_iff (k := k) (j + 1) p).mp
      (SModEq.zero.mp (hp (j + 1))) j (Nat.lt_succ_self j)
  prec' f hf := by
    refine ⟨PowerSeries.mk (fun j => coeff j (f (j + 1))), fun n => ?_⟩
    rw [SModEq.sub_mem, series_mem_iff]
    intro j hj
    have h := (series_mem_iff (k := k) (j + 1) _).mp
      (SModEq.sub_mem.mp (hf (Nat.succ_le_of_lt hj))) j (Nat.lt_succ_self j)
    simp only [map_sub, coeff_mk, sub_eq_zero] at h ⊢
    exact h.symm

private theorem exists_equiv :
    Nonempty (A⟦X⟧ ≃ₗ[k⟦X⟧] AdicCompletion (variableIdeal k) (k⟦X⟧ ⊗[k] A)) := by
  have := series_isAdicComplete (k := k) (A := A)
  let e := LinearEquiv.ofBijective _ (completion_tensorToSeries_bijective (k := k) (A := A))
  exact ⟨(AdicCompletion.ofLinearEquiv (variableIdeal k) A⟦X⟧).trans
    (e.restrictScalars k⟦X⟧).symm⟩

end

end OMA.S_mo_396568

theorem OMA.solution : type_of% @OMA.S_mo_396568.main := by
  intro k A _ _ _ _ _
  exact OMA.S_mo_396568.exists_equiv
