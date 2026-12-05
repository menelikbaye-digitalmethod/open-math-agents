import OMAStatements.S_mo_29849

/-!
Take A = ℚ[X], S the powers of X and M = A (written as Fin 1 → A). Identify S⁻¹M with the
Laurent polynomials ℚ[T, T⁻¹] and let φ add to f the constant polynomial equal to the
coefficient of T⁻¹ in f. Then φ is an additive automorphism fixing every m/1, so transporting
the usual action along φ gives a second structure with (a/1)·(m/1) = (am)/1. It differs from
the usual one: X·(φ(T⁻¹)) = X·(T⁻¹ + 1) = 1 + X, while the transported action gives
φ(X·T⁻¹) = φ(1) = 1.
-/

namespace OMA.P_mo_29849

open Polynomial LaurentPolynomial OMA.S_mo_29849

abbrev A := Polynomial ℚ
noncomputable abbrev S : Submonoid A := Submonoid.powers (X : ℚ[X])
abbrev M := Fin 1 → A
abbrev L := LocalizedModule S M

noncomputable def f : M →ₗ[A] ℚ[T;T⁻¹] :=
  Algebra.linearMap A ℚ[T;T⁻¹] ∘ₗ (LinearEquiv.funUnique (Fin 1) A A).toLinearMap

instance : IsLocalizedModule S f := by
  unfold f
  infer_instance

noncomputable def ψ : L ≃ₗ[A] ℚ[T;T⁻¹] := IsLocalizedModule.iso S f

lemma ψ_mk (m : M) : ψ (LocalizedModule.mk m 1) = toLaurent (m 0) := by
  simp [ψ, f]

lemma coeff_toLaurent_neg_one (p : A) : (toLaurent p).coeff (-1) = 0 := by
  rw [← Finsupp.notMem_support_iff, support_coeff_toLaurent]
  simp

noncomputable def φ₀ : ℚ[T;T⁻¹] ≃+ ℚ[T;T⁻¹] where
  toFun f := f + LaurentPolynomial.C (f.coeff (-1))
  invFun f := f - LaurentPolynomial.C (f.coeff (-1))
  left_inv f := by simp [AddMonoidAlgebra.coeff_add, LaurentPolynomial.C_apply]
  right_inv f := by simp [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add,
    LaurentPolynomial.C_apply]
  map_add' f g := by simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]; abel

lemma φ₀_apply (f : ℚ[T;T⁻¹]) : φ₀ f = f + LaurentPolynomial.C (f.coeff (-1)) := rfl

noncomputable def φ : L ≃+ L := ψ.toAddEquiv.trans (φ₀.trans ψ.symm.toAddEquiv)

lemma φ_apply (x : L) : φ x = ψ.symm (φ₀ (ψ x)) := rfl

lemma φ_mk (m : M) : φ (LocalizedModule.mk m 1) = LocalizedModule.mk m 1 := by
  rw [φ_apply, ψ_mk, φ₀_apply, coeff_toLaurent_neg_one, map_zero, add_zero, ← ψ_mk,
    LinearEquiv.symm_apply_apply]

lemma φ_symm_mk (m : M) : φ.symm (LocalizedModule.mk m 1) = LocalizedModule.mk m 1 := by
  conv_lhs => rw [← φ_mk m]
  exact φ.symm_apply_apply _

noncomputable def newSMul (r : Localization S) (x : L) : L := φ (r • φ.symm x)

noncomputable def newInst : Module (Localization S) L where
  smul := newSMul
  one_smul x := by
    change φ ((1 : Localization S) • φ.symm x) = x
    simp
  mul_smul r s x := by
    change φ ((r * s) • φ.symm x) = φ (r • φ.symm (φ (s • φ.symm x)))
    simp [mul_smul]
  smul_zero r := by
    change φ (r • φ.symm 0) = 0
    simp
  smul_add r x y := by
    change φ (r • φ.symm (x + y)) = φ (r • φ.symm x) + φ (r • φ.symm y)
    simp [smul_add]
  add_smul r s x := by
    change φ ((r + s) • φ.symm x) = φ (r • φ.symm x) + φ (s • φ.symm x)
    simp [add_smul]
  zero_smul x := by
    change φ ((0 : Localization S) • φ.symm x) = 0
    simp

lemma newInst_compat (a : A) (m : M) :
    @SMul.smul _ _ newInst.toSMul (algebraMap A (Localization S) a)
      (LocalizedModule.mk m 1) = LocalizedModule.mk (a • m) 1 := by
  show φ (algebraMap A (Localization S) a • φ.symm (LocalizedModule.mk m 1)) = _
  rw [φ_symm_mk, algebraMap_smul, LocalizedModule.smul'_mk, φ_mk]

lemma ψ_smul (r : A) (x : L) :
    ψ (algebraMap A (Localization S) r • x) = toLaurent r * ψ x := by
  rw [algebraMap_smul, LinearEquiv.map_smul, Algebra.smul_def]
  rfl

lemma newInst_ne : newInst ≠ usual A S M := by
  intro h
  set r := algebraMap A (Localization S) X
  set y : L := ψ.symm (T (-1))
  have key : @SMul.smul _ _ newInst.toSMul r (φ y) = r • φ y := by rw [h]; rfl
  change φ (r • φ.symm (φ y)) = r • φ y at key
  rw [AddEquiv.symm_apply_apply] at key
  have h2 := congrArg ψ key
  simp only [r, y, φ_apply, LinearEquiv.apply_symm_apply, ψ_smul, φ₀_apply,
    toLaurent_X] at h2
  have e1 : (T 1 * T (-1) : ℚ[T;T⁻¹]) = 1 := by rw [← T_add]; norm_num [T_zero]
  have c1 : (1 : ℚ[T;T⁻¹]).coeff (-1) = 0 := by rw [← T_zero, T_apply]; norm_num
  have c2 : (T (-1) : ℚ[T;T⁻¹]).coeff (-1) = 1 := by rw [T_apply]; simp
  have c3 : (1 : ℚ[T;T⁻¹]).coeff 1 = 0 := by rw [← T_zero, T_apply]; norm_num
  rw [e1, c1, c2, map_zero, add_zero, map_one, mul_add, e1, mul_one] at h2
  have h3 := congrArg (fun f : ℚ[T;T⁻¹] => f.coeff 1) h2
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, c3, T_apply, if_pos] at h3
  norm_num at h3

end OMA.P_mo_29849

open OMA.P_mo_29849 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_29849.main) := by
  intro h
  exact newInst_ne (h _ _ _ newInst newInst_compat)
