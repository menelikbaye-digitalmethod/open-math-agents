import OMAStatements.S_mo_344326

namespace Mo344326

noncomputable section

open MvPolynomial RingTheory.Sequence

abbrev B : Type := MvPolynomial (Fin 2) ℚ

abbrev originIdeal : Ideal B := RingHom.ker (constantCoeff : B →+* ℚ)

instance : originIdeal.IsPrime := by
  simpa [originIdeal] using RingHom.ker_isPrime (constantCoeff : B →+* ℚ)

abbrev loc : Type := Localization.AtPrime originIdeal

instance locAlgebra : Algebra ℚ loc :=
  ((algebraMap B loc).comp (algebraMap ℚ B)).toAlgebra

def imgX : loc := algebraMap B loc (X 0)

def imgU : loc := algebraMap B loc (1 + X 0 * X 1)

def xloc : Fin 1 → loc := fun _ => imgX

def uloc : Fin 1 → loc := fun _ => imgU

def g (i : Fin 2) : loc := if i = 0 then imgX else imgU

def ψ : B →ₐ[ℚ] loc := aeval g

def fcoeff (i : Fin 2) : B := if i = 0 then X 0 else X 1 - 1

def xvec (i : Fin 2) : loc := if i = 0 then - algebraMap B loc (X 1) else 1

def φ : MvPolynomial (Fin 1 ⊕ Fin 1) ℚ →ₐ[ℚ] loc := aeval (Sum.elim xloc uloc)

lemma X_mem_origin : (X 0 : B) ∈ originIdeal := by
  simp [originIdeal, RingHom.mem_ker, constantCoeff_X]

lemma imgX_mem_max : imgX ∈ IsLocalRing.maximalIdeal loc := by
  simpa [imgX] using
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (S := loc) (I := originIdeal) (X 0)).mpr
      X_mem_origin

lemma imgU_isUnit : IsUnit imgU := by
  have hmem : (1 + X 0 * X 1 : B) ∈ originIdeal.primeCompl := by
    rw [Ideal.mem_primeCompl_iff]
    simp [originIdeal, RingHom.mem_ker, map_add, map_mul, map_one, constantCoeff_X]
  simpa [imgU] using
    IsLocalization.map_units (S := loc) (M := originIdeal.primeCompl) ⟨1 + X 0 * X 1, hmem⟩

lemma imgX_ne_zero : imgX ≠ 0 := by
  intro h
  rw [imgX, ← map_zero (algebraMap B loc)] at h
  exact X_ne_zero 0 (FaithfulSMul.algebraMap_injective B loc h)

lemma imgX_smulRegular : IsSMulRegular loc imgX :=
  IsLeftRegular.isSMulRegular
    (isLeftRegular_of_non_zero_divisor imgX fun _ hx =>
      Or.resolve_left (mul_eq_zero.mp hx) imgX_ne_zero)

lemma xloc_regular : IsRegular loc (List.ofFn xloc) := by
  have hlist : List.ofFn xloc = [imgX] := by
    simp [xloc, List.ofFn_succ, List.ofFn_zero]
  rw [hlist]
  refine IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal loc ?_ ?_
  · intro r hr
    simp only [List.mem_singleton] at hr
    simpa [hr] using imgX_mem_max
  · rw [isWeaklyRegular_singleton_iff loc imgX]
    exact imgX_smulRegular

lemma X_dvd_of_linear {A : Type*} [CommRing A] [IsDomain A] {t : A} (ht : t - 1 ≠ 0)
    {p q : Polynomial A} (h : Polynomial.X * p + Polynomial.C (t - 1) * q = 0) :
    Polynomial.X ∣ q := by
  have h0 := congrArg (fun r : Polynomial A => r.coeff 0) h
  rw [Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, zero_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_zero] at h0
  exact Polynomial.X_dvd_iff.mpr (Or.resolve_left (mul_eq_zero.mp h0) ht)

lemma t_sub_one_ne_zero : (X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) - 1 ≠ 0 := by
  intro h
  apply_fun constantCoeff at h
  rw [map_sub, map_one, constantCoeff_X, map_zero, zero_sub] at h
  exact one_ne_zero (neg_eq_zero.mp h)

lemma fcoeff_zero : fcoeff 0 = X 0 := by
  simp [fcoeff]

lemma fcoeff_one : fcoeff 1 = X 1 - 1 := by
  simp [fcoeff, show (1 : Fin 2) ≠ 0 by decide]

lemma xvec_one : xvec 1 = 1 := by
  simp [xvec, show (1 : Fin 2) ≠ 0 by decide]

lemma coeff_relation : ψ (X 0) * xvec 0 + ψ (X 1 - 1) * xvec 1 = 0 := by
  rw [ψ, map_sub, map_one, aeval_X, aeval_X]
  have hg0 : g 0 = imgX := by simp [g]
  have hg1 : g 1 = imgU := by simp [g, show (1 : Fin 2) ≠ 0 by decide]
  have hx0 : xvec 0 = - algebraMap B loc (X 1) := by simp [xvec]
  rw [hg0, hg1, hx0, xvec_one, mul_one, imgX, imgU, map_add, map_mul, map_one]
  ring

lemma coeff_sum_shape (a0 a1 : B) (h : X 0 * a0 + (X 1 - 1) * a1 = 0) :
    Polynomial.X ∣ finSuccEquiv ℚ 1 a1 := by
  have hE := congrArg (finSuccEquiv ℚ 1) h
  rw [map_add, map_mul, map_mul, map_zero, finSuccEquiv_X_zero, map_sub, map_one] at hE
  have hidx : (1 : Fin 2) = Fin.succ (0 : Fin 1) := by
    apply Fin.ext
    rfl
  rw [show (X (1 : Fin 2) : B) = X (Fin.succ (0 : Fin 1)) by rw [hidx],
    finSuccEquiv_X_succ, ← Polynomial.C_1, ← Polynomial.C_sub] at hE
  exact X_dvd_of_linear t_sub_one_ne_zero hE

lemma factor_through_X {a1 : B} {q : Polynomial (MvPolynomial (Fin 1) ℚ)}
    (hq : finSuccEquiv ℚ 1 a1 = Polynomial.X * q) :
    a1 = X 0 * (finSuccEquiv ℚ 1).symm q := by
  apply (finSuccEquiv ℚ 1).injective
  rw [hq, map_mul, finSuccEquiv_X_zero, AlgEquiv.apply_symm_apply]

set_option maxHeartbeats 1000000 in
lemma one_is_multiple (hFlat : ψ.toRingHom.Flat) : ∃ z : loc, imgX * z = 1 := by
  let alg : Algebra B loc := ψ.toRingHom.toAlgebra
  let mod : Module B loc := @Algebra.toModule B loc _ _ alg
  have hflat : @Module.Flat B loc _ _ mod := by
    simpa [RingHom.Flat] using hFlat
  letI : SMul B loc := alg.toSMul
  have hsm (r : B) (z : loc) : r • z = ψ r * z := by
    simpa [RingHom.algebraMap_toAlgebra, AlgHom.coe_toRingHom] using alg.smul_def' r z
  have hsum : ∑ i : Fin 2, fcoeff i • xvec i = 0 := by
    rw [Fin.sum_univ_two, fcoeff_zero, fcoeff_one, hsm, hsm]
    exact coeff_relation
  obtain ⟨k, a, yv, hx, ha⟩ :=
    @Module.Flat.isTrivialRelation_of_sum_smul_eq_zero B loc _ _ mod hflat (Fin 2) _
      fcoeff xvec hsum
  have hdiv : ∀ j : Fin k, Polynomial.X ∣ finSuccEquiv ℚ 1 (a 1 j) := by
    intro j
    refine coeff_sum_shape (a 0 j) (a 1 j) ?_
    simpa [Fin.sum_univ_two, fcoeff_zero, fcoeff_one] using ha j
  choose q hq using hdiv
  have hone : (1 : loc) = ∑ j : Fin k, ψ (a 1 j) * yv j := by
    rw [← xvec_one, hx 1]
    simp_rw [hsm]
  refine ⟨∑ j : Fin k, ψ ((finSuccEquiv ℚ 1).symm (q j)) * yv j, ?_⟩
  rw [hone]
  have hpoint : ∀ j : Fin k,
      ψ (a 1 j) * yv j = imgX * (ψ ((finSuccEquiv ℚ 1).symm (q j)) * yv j) := by
    intro j
    rw [factor_through_X (hq j), map_mul, ψ, aeval_X]
    have hg : g 0 = imgX := by simp [g]
    rw [hg, mul_assoc]
  simp_rw [hpoint]
  rw [← Finset.mul_sum]

lemma not_unit_multiple : ¬ ∃ z : loc, imgX * z = 1 := by
  rintro ⟨z, hz⟩
  obtain ⟨a, m, hmk⟩ :=
    IsLocalization.exists_mk'_eq (M := originIdeal.primeCompl) (S := loc) z
  have hmulmk : algebraMap B loc (X 0) * IsLocalization.mk' loc a m = 1 := by
    simpa [imgX, hmk] using hz
  have hcross :
      IsLocalization.mk' loc (X 0 * a) m =
        IsLocalization.mk' loc (1 : B) (1 : originIdeal.primeCompl) := by
    calc
      IsLocalization.mk' loc (X 0 * a) m
          = algebraMap B loc (X 0) * IsLocalization.mk' loc a m :=
            (IsLocalization.mul_mk'_eq_mk'_of_mul (X 0) a m).symm
      _ = 1 := hmulmk
      _ = algebraMap B loc (1 : B) := by simp
      _ = IsLocalization.mk' loc (1 : B) (1 : originIdeal.primeCompl) :=
            (IsLocalization.mk'_one (S := loc) (1 : B)).symm
  have heq := (IsLocalization.mk'_eq_iff_eq' (S := loc)).mp hcross
  have hnum : X 0 * a = (m : B) :=
    FaithfulSMul.algebraMap_injective B loc (by simpa [mul_one, one_mul] using heq)
  have hcoeff : constantCoeff (m : B) = 0 := by
    have h := congrArg constantCoeff hnum
    simpa [map_mul, constantCoeff_X] using h.symm
  have hm : constantCoeff (m : B) ≠ 0 := by
    intro h0
    exact m.property (by simpa [originIdeal, RingHom.mem_ker] using h0)
  exact hm hcoeff

lemma g_apply_equiv (i : Fin 1 ⊕ Fin 1) :
    g (finSumFinEquiv (m := 1) (n := 1) i) = Sum.elim xloc uloc i := by
  rcases i with i | i
  · have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have h0 : finSumFinEquiv (m := 1) (n := 1) (Sum.inl (0 : Fin 1)) = (0 : Fin 2) := by
      decide
    simp [g, xloc, imgX, h0]
  · have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have h1 : finSumFinEquiv (m := 1) (n := 1) (Sum.inr (0 : Fin 1)) = (1 : Fin 2) := by
      decide
    simp [g, uloc, imgU, h1, show (1 : Fin 2) ≠ 0 by decide]

def sourceEquiv : MvPolynomial (Fin 1 ⊕ Fin 1) ℚ ≃ₐ[ℚ] B :=
  renameEquiv ℚ (finSumFinEquiv (m := 1) (n := 1))

lemma rename_bridge : ψ.comp (rename (finSumFinEquiv (m := 1) (n := 1))) = φ := by
  rw [ψ, φ, aeval_comp_rename]
  congr 1
  funext i
  exact g_apply_equiv i

lemma psi_factors : ψ.toRingHom = φ.toRingHom.comp sourceEquiv.symm.toAlgHom.toRingHom := by
  refine RingHom.ext fun p => ?_
  have hrename : rename (finSumFinEquiv (m := 1) (n := 1))
      (rename (finSumFinEquiv (m := 1) (n := 1)).symm p) = p := by
    rw [rename_rename, Equiv.self_comp_symm, rename_id_apply]
  calc
    ψ.toRingHom p = ψ p := rfl
    _ = ψ (rename (finSumFinEquiv (m := 1) (n := 1))
        (rename (finSumFinEquiv (m := 1) (n := 1)).symm p)) := by rw [hrename]
    _ = (ψ.comp (rename (finSumFinEquiv (m := 1) (n := 1))))
          (rename (finSumFinEquiv (m := 1) (n := 1)).symm p) := by
        simp [AlgHom.comp_apply]
    _ = φ (rename (finSumFinEquiv (m := 1) (n := 1)).symm p) := by rw [rename_bridge]
    _ = φ (sourceEquiv.symm p) := by simp [sourceEquiv, renameEquiv_symm, renameEquiv_apply]
    _ = (φ.toRingHom.comp sourceEquiv.symm.toAlgHom.toRingHom) p := rfl

lemma phi_not_flat : ¬ φ.toRingHom.Flat := by
  intro hφ
  have hren : sourceEquiv.symm.toAlgHom.toRingHom.Flat :=
    RingHom.Flat.of_bijective sourceEquiv.symm.bijective
  have hψ : ψ.toRingHom.Flat := by
    rw [psi_factors]
    exact RingHom.Flat.comp hren hφ
  exact not_unit_multiple (one_is_multiple hψ)

abbrev Pq : Type := MvPolynomial (Fin 1 ⊕ Fin 1) ℚ
abbrev Kq : Type := FractionRing Pq

def σq : Pq →ₐ[ℚ] B := aeval (Sum.elim (fun _ => (X 0 : B)) (fun _ => 1 + X 0 * X 1))

def sK : Kq := algebraMap Pq Kq (X (Sum.inl 0))
def tK : Kq := algebraMap Pq Kq (X (Sum.inr 0))

lemma sK_ne_zero : sK ≠ 0 := by
  intro h
  have h' : algebraMap Pq Kq (X (Sum.inl 0)) = 0 := by
    simp only [sK] at h
    exact h
  exact X_ne_zero _ ((IsLocalization.injective (S := Kq) (M := nonZeroDivisors Pq) le_rfl)
    (h'.trans (map_zero _).symm))

def vecK : Fin 2 → Kq := ![sK, (tK - 1) / sK]

lemma vecK_zero : vecK 0 = sK := by simp [vecK]

lemma vecK_one : vecK 1 = (tK - 1) / sK := by simp [vecK]

def ιq : B →+* Kq := eval₂Hom ((algebraMap Pq Kq).comp C) vecK

lemma ιq_X0 : ιq (X 0) = sK := by
  simp [ιq, vecK_zero]

lemma ιq_poly : ιq (1 + X 0 * X 1) = 1 + sK * ((tK - 1) / sK) := by
  simp [ιq, vecK_zero, vecK_one]

lemma cancel_sK : 1 + sK * ((tK - 1) / sK) = tK := by
  rw [mul_div_assoc', mul_div_cancel_left₀ _ sK_ne_zero]
  ring

lemma ιq_comp_σq : ιq.comp σq.toRingHom = algebraMap Pq Kq := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [ιq, σq]
    have hC : (C r : Pq) = algebraMap ℚ Pq r :=
      (RingHom.ext_iff.mp (algebraMap_eq (σ := Fin 1 ⊕ Fin 1) ℚ) r).symm
    rw [hC, ← IsScalarTower.algebraMap_apply ℚ Pq Kq r]
    exact (eq_ratCast (algebraMap ℚ Kq) r).symm
  · intro i
    rcases i with i | i
    · have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      simp [σq, ιq_X0, sK]
    · have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      simp only [RingHom.comp_apply]
      have hσ : σq (X (Sum.inr 0)) = 1 + X 0 * X 1 := by simp [σq]
      have hcoe : σq.toRingHom (X (Sum.inr 0)) = σq (X (Sum.inr 0)) := rfl
      rw [hcoe, hσ, ιq_poly, cancel_sK]
      rfl

lemma σq_injective : Function.Injective σq := by
  have h : Function.Injective (ιq.comp σq.toRingHom) := by
    rw [ιq_comp_σq]
    exact IsLocalization.injective (S := Kq) (M := nonZeroDivisors Pq) le_rfl
  intro a b hab
  exact h (congrArg ιq hab)

def ιB : B →ₐ[ℚ] loc := { algebraMap B loc with commutes' := fun _ => rfl }

lemma ιB_injective : Function.Injective ιB := FaithfulSMul.algebraMap_injective B loc

lemma witness_indep : AlgebraicIndependent ℚ (Sum.elim xloc uloc) := by
  rw [algebraicIndependent_iff_injective_aeval]
  have hcomp : (MvPolynomial.aeval (Sum.elim xloc uloc) : Pq →ₐ[ℚ] loc) = ιB.comp σq := by
    apply MvPolynomial.algHom_ext
    intro i
    rcases i with i | i <;>
      simp only [AlgHom.comp_apply, σq, aeval_X, Sum.elim_inl, Sum.elim_inr] <;> rfl
  rw [hcomp]
  exact ιB_injective.comp σq_injective

lemma local_fails : ¬ OMA.S_mo_344326.localPolynomialFlat := by
  intro h
  have hmem : ∀ i, xloc i ∈ IsLocalRing.maximalIdeal loc := by
    intro i
    fin_cases i
    simpa [xloc] using imgX_mem_max
  have hunit : ∀ i, IsUnit (uloc i) := by
    intro i
    fin_cases i
    simpa [uloc] using imgU_isUnit
  have hflat :=
    h (k := ℚ) (R := loc) (r := 1) (s := 1) (x := xloc) (u := uloc) witness_indep hmem hunit
      xloc_regular
  exact phi_not_flat hflat

end

end Mo344326

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344326.main) := by
  intro h
  exact Mo344326.local_fails h.1
