import OMAStatements.S_mo_315258

namespace MO315258Disproof

open MvPolynomial Polynomial

noncomputable def f : Fin 3 → MvPolynomial (Fin 5) ℂ
  | 0 => MvPolynomial.X 0 * MvPolynomial.X 1
  | 1 => MvPolynomial.X 0 * MvPolynomial.X 2
  | 2 => MvPolynomial.X 3 * MvPolynomial.X 1 + MvPolynomial.X 4 * MvPolynomial.X 2

lemma surjective_of_pid (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [Algebra ℂ R] : Function.Surjective (affineMap f : (Fin 5 → R) → (Fin 3 → R)) := by
  intro y
  by_cases h0 : y 0 = 0 ∧ y 1 = 0
  · refine ⟨![0, 1, 0, y 2, 0], ?_⟩
    ext i
    fin_cases i <;> simp [affineMap, f, h0.1, h0.2]
  · set I : Ideal R := Ideal.span ({y 0, y 1} : Set R)
    let d : R := Submodule.IsPrincipal.generator I
    have hI : I = Ideal.span ({d} : Set R) :=
      (Submodule.IsPrincipal.span_singleton_generator I).symm
    have hy0_mem : y 0 ∈ Ideal.span ({d} : Set R) := hI ▸ Ideal.subset_span (by simp)
    have hy1_mem : y 1 ∈ Ideal.span ({d} : Set R) := hI ▸ Ideal.subset_span (by simp)
    have hd_ne : d ≠ 0 := by
      intro hd0
      apply h0
      have h0' := hy0_mem
      have h1' := hy1_mem
      rw [hd0, Ideal.span_singleton_zero, Ideal.mem_bot] at h0' h1'
      exact ⟨h0', h1'⟩
    rw [Ideal.mem_span_singleton] at hy0_mem hy1_mem
    rcases hy0_mem with ⟨u, hu⟩
    rcases hy1_mem with ⟨v, hv⟩
    have hd_mem : d ∈ I := hI.symm ▸ Ideal.subset_span (by simp)
    rw [Ideal.mem_span_pair] at hd_mem
    rcases hd_mem with ⟨a', b', hab'⟩
    have h1 : a' * u + b' * v = 1 := by
      apply mul_left_cancel₀ hd_ne
      calc
        d * (a' * u + b' * v) = a' * (d * u) + b' * (d * v) := by ring
        _ = a' * y 0 + b' * y 1 := by rw [← hu, ← hv]
        _ = d := hab'
        _ = d * 1 := (mul_one d).symm
    refine ⟨![d, u, v, y 2 * a', y 2 * b'], ?_⟩
    ext i
    fin_cases i
    · simp [affineMap, f, hu]
    · simp [affineMap, f, hv]
    · simp only [affineMap, f, map_add, map_mul, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      calc
        y 2 * a' * u + y 2 * b' * v = y 2 * (a' * u + b' * v) := by ring
        _ = y 2 * 1 := by rw [h1]
        _ = y 2 := mul_one _

abbrev A : Type := Polynomial ℂ
abbrev K : Type := FractionRing A

noncomputable def g : A := Polynomial.X ^ 3 - Polynomial.X
noncomputable def P : Polynomial K := Polynomial.X ^ 2 - Polynomial.C (algebraMap A K g)

lemma g_natDegree : g.natDegree = 3 := by
  unfold g
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · exact Polynomial.natDegree_X_pow 3
  · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
    omega

lemma g_ne_zero : g ≠ 0 := by
  intro h
  have := g_natDegree
  rw [h, Polynomial.natDegree_zero] at this
  omega

lemma g_eval_zero : g.eval 0 = 0 := by
  simp [g]

lemma isUnit_of_sq_dvd_g {q : A} (hq : q * q ∣ g) : IsUnit q := by
  rcases hq with ⟨h, hh⟩
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_mul] at hh
    exact g_ne_zero hh
  by_contra hnu
  have hdeg : q.degree ≠ 0 := by
    intro hd
    exact hnu (Polynomial.isUnit_iff_degree_eq_zero.mpr hd)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q hdeg
  have hqr : q.eval r = 0 := hr
  have hg_eval : g.eval r = 0 := by
    rw [hh]
    simp [hqr]
  have hr1 : r ^ 3 - r = 0 := by
    simpa [g] using hg_eval
  have hg_deriv : (Polynomial.derivative g).eval r = 0 := by
    rw [hh]
    simp [Polynomial.derivative_mul, hqr]
  have hderiv_g : Polynomial.derivative g = 3 * Polynomial.X ^ 2 - 1 := by
    unfold g
    simp [Polynomial.derivative_sub, Polynomial.derivative_pow]
    rfl
  have hr2 : 3 * r ^ 2 - 1 = 0 := by
    rw [hderiv_g] at hg_deriv
    simpa using hg_deriv
  have hr0 : r = 0 := by
    have h2r : (-2 : ℂ) * r = 0 := by
      calc
        (-2 : ℂ) * r = 3 * (r ^ 3 - r) - r * (3 * r ^ 2 - 1) := by ring
        _ = 0 := by rw [hr1, hr2]; ring
    exact (mul_eq_zero.mp h2r).resolve_left (by norm_num)
  rw [hr0] at hr2
  norm_num at hr2

lemma P_monic : P.Monic :=
  Polynomial.monic_X_pow_sub_C _ (by norm_num)

lemma P_ne_zero : P ≠ 0 := P_monic.ne_zero

lemma P_natDegree : P.natDegree = 2 := by
  unfold P
  exact Polynomial.natDegree_X_pow_sub_C

lemma P_no_root (c : K) : P.eval c ≠ 0 := by
  intro hc
  have hc2 : c ^ 2 = algebraMap A K g := by
    have : c ^ 2 - algebraMap A K g = 0 := by simpa [P] using hc
    exact sub_eq_zero.mp this
  obtain ⟨p, q, hq0_mem, rfl⟩ := IsFractionRing.div_surjective (A := A) c
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq0_mem
  have hqK : algebraMap A K q ≠ 0 := by
    intro h
    exact hq0 (IsFractionRing.injective A K (by simpa using h))
  have heqK : algebraMap A K (p ^ 2) = algebraMap A K (q ^ 2 * g) := by
    rw [map_pow, map_mul, map_pow]
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hqK)] at hc2
    rw [hc2, mul_comm]
  have heqA : p ^ 2 = q ^ 2 * g := IsFractionRing.injective A K heqK
  have hp0 : p ≠ 0 := by
    intro hp
    rw [hp, zero_pow (by norm_num)] at heqA
    exact mul_ne_zero (pow_ne_zero 2 hq0) g_ne_zero heqA.symm
  have hdeg := congrArg Polynomial.natDegree heqA
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul (pow_ne_zero 2 hq0) g_ne_zero,
    Polynomial.natDegree_pow, g_natDegree] at hdeg
  omega

lemma P_irreducible : Irreducible P := by
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [P_natDegree] at h0
    omega
  · intro a b hab
    have ha0 : a ≠ 0 := by
      intro h; rw [h, zero_mul] at hab; exact P_ne_zero hab
    have hb0 : b ≠ 0 := by
      intro h; rw [h, mul_zero] at hab; exact P_ne_zero hab
    have hdeg : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, P_natDegree]
    by_cases ha : a.natDegree = 0
    · left
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree ha0, ha]; rfl)
    · by_cases hb : b.natDegree = 0
      · right
        exact Polynomial.isUnit_iff_degree_eq_zero.mpr
          (by rw [Polynomial.degree_eq_natDegree hb0, hb]; rfl)
      · have ha1 : a.natDegree = 1 := by omega
        have hda : a.degree = 1 := by rw [Polynomial.degree_eq_natDegree ha0, ha1]; rfl
        obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one hda
        have hPr : P.eval r = 0 := by
          rw [hab, Polynomial.eval_mul, hr, zero_mul]
        exact False.elim (P_no_root r hPr)

instance : Fact (Irreducible P) := ⟨P_irreducible⟩

abbrev L : Type := AdjoinRoot P

local instance : IsDomain L := @instIsDomain L (inferInstance : Field L).toSemifield

noncomputable def θ : L := AdjoinRoot.root P

lemma θ_sq : θ ^ 2 = algebraMap K L (algebraMap A K g) := by
  have hroot : Polynomial.aeval θ P = 0 := by
    simp [θ, AdjoinRoot.aeval_eq]
  have : θ ^ 2 - algebraMap K L (algebraMap A K g) = 0 := by
    simpa [P] using hroot
  exact sub_eq_zero.mp this

lemma θ_sq_A : θ ^ 2 = algebraMap A L g := by
  rw [θ_sq, ← IsScalarTower.algebraMap_apply A K L]

lemma exists_repr_K (z : L) : ∃ u v : K, z = algebraMap K L u + algebraMap K L v * θ := by
  let pb := AdjoinRoot.powerBasis P_ne_zero
  have hdim : pb.dim = 2 := by
    change P.natDegree = 2
    exact P_natDegree
  have hz := pb.basis.sum_repr z
  refine ⟨pb.basis.repr z ⟨0, by omega⟩, pb.basis.repr z ⟨1, by omega⟩, ?_⟩
  conv_lhs => rw [← hz]
  have hsum : ∀ (fn : Fin pb.dim → L),
      (∑ i : Fin pb.dim, fn i) = fn ⟨0, by omega⟩ + fn ⟨1, by omega⟩ := by
    intro fn
    have hfin : (Finset.univ : Finset (Fin pb.dim)) =
        {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext ⟨i, hi⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq,
        true_iff]
      omega
    rw [hfin, Finset.sum_pair (by intro h; simp [Fin.mk.injEq] at h)]
  rw [hsum]
  simp only [PowerBasis.basis_eq_pow, Algebra.smul_def, pow_zero, pow_one, mul_one]
  rfl

lemma unique_repr_K {u₁ v₁ u₂ v₂ : K}
    (h : algebraMap K L u₁ + algebraMap K L v₁ * θ =
      algebraMap K L u₂ + algebraMap K L v₂ * θ) : u₁ = u₂ ∧ v₁ = v₂ := by
  have hsub : algebraMap K L (u₁ - u₂) + algebraMap K L (v₁ - v₂) * θ = 0 := by
    rw [map_sub, map_sub]
    linear_combination h
  have hv : v₁ - v₂ = 0 := by
    by_contra hvne
    have hθ : θ = algebraMap K L (-(u₁ - u₂) / (v₁ - v₂)) := by
      have hvL : algebraMap K L (v₁ - v₂) ≠ 0 := by
        intro hv0
        exact hvne ((algebraMap K L).injective (by simpa using hv0))
      apply mul_left_cancel₀ hvL
      rw [← map_mul, mul_div_cancel₀ _ hvne, map_neg]
      linear_combination hsub
    have hsq := congrArg (· ^ 2) hθ
    rw [θ_sq, ← map_pow] at hsq
    have hK : algebraMap A K g = (-(u₁ - u₂) / (v₁ - v₂)) ^ 2 :=
      (algebraMap K L).injective hsq
    apply P_no_root (-(u₁ - u₂) / (v₁ - v₂))
    simp [P, hK]
  have hv_eq : v₁ = v₂ := sub_eq_zero.mp hv
  rw [hv, map_zero, zero_mul, add_zero] at hsub
  have hu_eq : u₁ = u₂ := sub_eq_zero.mp ((algebraMap K L).injective (by simpa using hsub))
  exact ⟨hu_eq, hv_eq⟩

lemma coprime_fraction (v : K) :
    ∃ p q : A, q ≠ 0 ∧ IsCoprime p q ∧ v = algebraMap A K p / algebraMap A K q := by
  obtain ⟨p, q, hq0_mem, rfl⟩ := IsFractionRing.div_surjective (A := A) v
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq0_mem
  set c := EuclideanDomain.gcd p q with hc_def
  have hc0 : c ≠ 0 := by
    intro hc
    exact hq0 (EuclideanDomain.gcd_eq_zero_iff.mp hc).2
  rcases EuclideanDomain.gcd_dvd_left p q with ⟨p', hp'⟩
  rcases EuclideanDomain.gcd_dvd_right p q with ⟨q', hq'⟩
  rw [← hc_def] at hp' hq'
  have hq'0 : q' ≠ 0 := by
    intro h
    rw [h, mul_zero] at hq'
    exact hq0 hq'
  have hcop : IsCoprime p' q' := by
    refine ⟨EuclideanDomain.gcdA p q, EuclideanDomain.gcdB p q, ?_⟩
    apply mul_left_cancel₀ hc0
    have hbez : c = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q :=
      EuclideanDomain.gcd_eq_gcd_ab p q
    calc
      c * (EuclideanDomain.gcdA p q * p' + EuclideanDomain.gcdB p q * q')
          = (c * p') * EuclideanDomain.gcdA p q + (c * q') * EuclideanDomain.gcdB p q := by ring
      _ = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q := by rw [← hp', ← hq']
      _ = c := hbez.symm
      _ = c * 1 := (mul_one c).symm
  refine ⟨p', q', hq'0, hcop, ?_⟩
  have hcK : algebraMap A K c ≠ 0 := by
    intro h
    exact hc0 (IsFractionRing.injective A K (by simpa using h))
  calc
    algebraMap A K p / algebraMap A K q
        = (algebraMap A K c * algebraMap A K p') / (algebraMap A K c * algebraMap A K q') := by
          rw [hp', hq', map_mul, map_mul]
    _ = algebraMap A K p' / algebraMap A K q' := mul_div_mul_left _ _ hcK

lemma integral_repr_A {z : L} (hz : IsIntegral A z) :
    ∃ p q : A, z = algebraMap A L p + algebraMap A L q * θ := by
  obtain ⟨u, v, rfl⟩ := exists_repr_K z
  by_cases hv : v = 0
  · subst hv
    simp only [map_zero, zero_mul, add_zero] at hz ⊢
    have hu_int : IsIntegral A u :=
      (isIntegral_algebraMap_iff (algebraMap K L).injective).mp hz
    obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp hu_int
    refine ⟨p, 0, ?_⟩
    rw [← hp, IsScalarTower.algebraMap_apply A K L]
    simp
  · let Q : Polynomial K :=
      Polynomial.X ^ 2 - Polynomial.C (2 * u) * Polynomial.X +
        Polynomial.C (u ^ 2 - v ^ 2 * algebraMap A K g)
    have hQ_monic : Q.Monic := by
      have h1 : (Polynomial.X ^ 2 - Polynomial.C (2 * u) * Polynomial.X : Polynomial K).Monic := by
        apply Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow 2)
        calc
          (Polynomial.C (2 * u) * Polynomial.X).degree ≤
              (Polynomial.C (2 * u)).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
          _ < 2 := by norm_num
          _ = (Polynomial.X ^ 2 : Polynomial K).degree := by simp
      apply h1.add_of_left
      calc
        (Polynomial.C (u ^ 2 - v ^ 2 * algebraMap A K g)).degree ≤ 0 := Polynomial.degree_C_le
        _ < 2 := by norm_num
        _ = (Polynomial.X ^ 2 - Polynomial.C (2 * u) * Polynomial.X : Polynomial K).degree := by
          rw [Polynomial.degree_sub_eq_left_of_degree_lt]
          · simp
          · calc
              (Polynomial.C (2 * u) * Polynomial.X).degree ≤
                  (Polynomial.C (2 * u)).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
              _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
              _ < 2 := by norm_num
              _ = (Polynomial.X ^ 2 : Polynomial K).degree := by simp
    have hQ_deg : Q.natDegree = 2 := by
      have hlt1 : (Polynomial.C (2 * u) * Polynomial.X : Polynomial K).natDegree <
          (Polynomial.X ^ 2 : Polynomial K).natDegree := by
        rw [Polynomial.natDegree_X_pow]
        calc
          (Polynomial.C (2 * u) * Polynomial.X).natDegree ≤
              (Polynomial.C (2 * u)).natDegree + Polynomial.X.natDegree :=
            Polynomial.natDegree_mul_le
          _ = 0 + 1 := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]
          _ < 2 := by norm_num
      have hsub_deg : (Polynomial.X ^ 2 - Polynomial.C (2 * u) * Polynomial.X : Polynomial K).natDegree = 2 := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt1, Polynomial.natDegree_X_pow]
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact hsub_deg
      · rw [hsub_deg, Polynomial.natDegree_C]
        omega
    have hQ_root : Polynomial.aeval (algebraMap K L u + algebraMap K L v * θ) Q = 0 := by
      simp only [Q, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
        map_ofNat]
      have hθ2 := θ_sq
      linear_combination (algebraMap K L v) ^ 2 * hθ2
    have hzK : IsIntegral K (algebraMap K L u + algebraMap K L v * θ) :=
      ⟨Q, hQ_monic, hQ_root⟩
    have hmin_eq : minpoly K (algebraMap K L u + algebraMap K L v * θ) = Q := by
      have hdvd : minpoly K (algebraMap K L u + algebraMap K L v * θ) ∣ Q :=
        minpoly.dvd K _ hQ_root
      have hmon : (minpoly K (algebraMap K L u + algebraMap K L v * θ)).Monic :=
        minpoly.monic hzK
      have hdeg_pos : 0 < (minpoly K (algebraMap K L u + algebraMap K L v * θ)).natDegree :=
        minpoly.natDegree_pos hzK
      have hdeg_le : (minpoly K (algebraMap K L u + algebraMap K L v * θ)).natDegree ≤ 2 := by
        rw [← hQ_deg]
        exact Polynomial.natDegree_le_of_dvd hdvd hQ_monic.ne_zero
      have hdeg_ne1 : (minpoly K (algebraMap K L u + algebraMap K L v * θ)).natDegree ≠ 1 := by
        intro h1
        set m := minpoly K (algebraMap K L u + algebraMap K L v * θ)
        have hm_eq : m = Polynomial.X + Polynomial.C (m.coeff 0) := by
          ext i
          rcases i with _ | _ | i
          · simp only [Polynomial.coeff_add, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
              zero_add]
          · rw [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_C,
              if_neg (by omega), add_zero]
            have := hmon.leadingCoeff
            rw [Polynomial.leadingCoeff, h1] at this
            exact this
          · rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero]
            rw [if_neg (by omega)]
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hm_root : Polynomial.aeval (algebraMap K L u + algebraMap K L v * θ) m = 0 :=
          minpoly.aeval K _
        rw [hm_eq] at hm_root
        simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hm_root
        have hrel : algebraMap K L (u + m.coeff 0) + algebraMap K L v * θ =
            algebraMap K L 0 + algebraMap K L 0 * θ := by
          rw [map_add, map_zero, zero_mul, add_zero]
          linear_combination hm_root
        exact hv (unique_repr_K hrel).2
      have hdeg_eq : (minpoly K (algebraMap K L u + algebraMap K L v * θ)).natDegree = 2 := by
        omega
      rcases hdvd with ⟨r, hr⟩
      have hr0 : r ≠ 0 := by
        intro h; rw [h, mul_zero] at hr; exact hQ_monic.ne_zero hr
      have hr_deg : r.natDegree = 0 := by
        have := congrArg Polynomial.natDegree hr
        rw [hQ_deg, Polynomial.natDegree_mul hmon.ne_zero hr0, hdeg_eq] at this
        omega
      have hr_lc : r.leadingCoeff = 1 := by
        have := congrArg Polynomial.leadingCoeff hr
        rw [hQ_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hmon.leadingCoeff, one_mul] at this
        exact this.symm
      have hr1 : r = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hr_deg]
        rw [Polynomial.leadingCoeff, hr_deg] at hr_lc
        rw [hr_lc, map_one]
      rw [hr1, mul_one] at hr
      exact hr.symm
    have hmap := minpoly.isIntegrallyClosed_eq_field_fractions' K hz
    rw [hmin_eq] at hmap
    have hcoeff1 := congrArg (fun p : Polynomial K => p.coeff 1) hmap
    have hQ1 : Q.coeff 1 = -(2 * u) := by
      simp only [Q, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    rw [hQ1, Polynomial.coeff_map] at hcoeff1
    set c₁ : A := (minpoly A (algebraMap K L u + algebraMap K L v * θ)).coeff 1
    let p : A := Polynomial.C (-1 / 2 : ℂ) * c₁
    have hp : algebraMap A K p = u := by
      have h2u : algebraMap A K c₁ = -(2 * u) := hcoeff1.symm
      have hhalf : algebraMap A K (Polynomial.C (-1 / 2 : ℂ)) * (-2 : K) = 1 := by
        have hA : Polynomial.C (-1 / 2 : ℂ) * (-2 : A) = 1 := by
          rw [← map_ofNat Polynomial.C 2, ← map_neg Polynomial.C, ← map_mul]
          norm_num
        have := congrArg (algebraMap A K) hA
        simpa [map_ofNat] using this
      calc
        algebraMap A K p = algebraMap A K (Polynomial.C (-1 / 2 : ℂ)) * algebraMap A K c₁ := by
          simp [p]
        _ = algebraMap A K (Polynomial.C (-1 / 2 : ℂ)) * (-(2 * u)) := by rw [h2u]
        _ = (algebraMap A K (Polynomial.C (-1 / 2 : ℂ)) * (-2 : K)) * u := by ring
        _ = 1 * u := by rw [hhalf]
        _ = u := one_mul u
    have hcoeff0 := congrArg (fun p : Polynomial K => p.coeff 0) hmap
    have hQ0 : Q.coeff 0 = u ^ 2 - v ^ 2 * algebraMap A K g := by
      simp only [Q, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    rw [hQ0, Polynomial.coeff_map] at hcoeff0
    set c₀ : A := (minpoly A (algebraMap K L u + algebraMap K L v * θ)).coeff 0
    have hv2g : v ^ 2 * algebraMap A K g = algebraMap A K (p ^ 2 - c₀) := by
      rw [map_sub, map_pow, hp]
      linear_combination -hcoeff0
    obtain ⟨num, den, hden0, hcop, hv_eq⟩ := coprime_fraction v
    have hdenK : algebraMap A K den ≠ 0 := by
      intro h
      exact hden0 (IsFractionRing.injective A K (by simpa using h))
    have hmulK : algebraMap A K (num ^ 2 * g) = algebraMap A K (den ^ 2 * (p ^ 2 - c₀)) := by
      rw [map_mul, map_pow, map_mul, map_pow]
      rw [hv_eq, div_pow] at hv2g
      have := congrArg (fun x => (algebraMap A K den) ^ 2 * x) hv2g
      rw [← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 hdenK)] at this
      exact this
    have hmulA : num ^ 2 * g = den ^ 2 * (p ^ 2 - c₀) :=
      IsFractionRing.injective A K hmulK
    have hdvd1 : den ^ 2 ∣ num ^ 2 * g := ⟨p ^ 2 - c₀, hmulA⟩
    have hcop2 : IsCoprime (den ^ 2) (num ^ 2) := (hcop.symm.pow)
    have hdvd2 : den * den ∣ g := by
      rw [← sq]
      exact hcop2.dvd_of_dvd_mul_left hdvd1
    have hden_unit : IsUnit den := isUnit_of_sq_dvd_g hdvd2
    rcases isUnit_iff_exists_inv.mp hden_unit with ⟨den_inv, hden_inv⟩
    let q : A := num * den_inv
    have hq : algebraMap A K q = v := by
      rw [hv_eq, eq_div_iff hdenK, ← map_mul]
      congr 1
      calc
        q * den = num * (den * den_inv) := by dsimp [q]; ring
        _ = num * 1 := by rw [hden_inv]
        _ = num := mul_one num
    refine ⟨p, q, ?_⟩
    rw [IsScalarTower.algebraMap_apply A K L, IsScalarTower.algebraMap_apply A K L, hp, hq]

lemma unique_repr_A {p₁ q₁ p₂ q₂ : A}
    (h : algebraMap A L p₁ + algebraMap A L q₁ * θ =
      algebraMap A L p₂ + algebraMap A L q₂ * θ) : p₁ = p₂ ∧ q₁ = q₂ := by
  simp only [IsScalarTower.algebraMap_apply A K L] at h
  have ⟨h1, h2⟩ := unique_repr_K h
  exact ⟨IsFractionRing.injective A K h1, IsFractionRing.injective A K h2⟩

abbrev R : Type := integralClosure A L

local instance : IsDomain R := Subalgebra.isDomain (integralClosure A L)

local instance : Module.Finite K L := by
  let pb := AdjoinRoot.powerBasis P_ne_zero
  exact Module.Finite.of_basis pb.basis

local instance : CharZero K :=
  charZero_of_injective_algebraMap (IsFractionRing.injective A K)

local instance : IsDedekindDomain R :=
  IsIntegralClosure.isDedekindDomain A K L R

noncomputable local instance : Algebra ℂ R :=
  Algebra.compHom R (algebraMap ℂ A)

noncomputable def XR : R :=
  ⟨algebraMap A L Polynomial.X, isIntegral_algebraMap⟩

noncomputable def θR : R :=
  ⟨θ, ⟨Polynomial.X ^ 2 - Polynomial.C g,
    Polynomial.monic_X_pow_sub_C g (by norm_num), by
      simp [θ_sq_A]⟩⟩

lemma not_surjective_R :
    ¬ Function.Surjective (affineMap f : (Fin 5 → R) → (Fin 3 → R)) := by
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj ![XR, θR, 1]
  have hx0 : x 0 * x 1 = XR := by
    have := congrFun hx 0
    simpa [affineMap, f] using this
  have hx1 : x 0 * x 2 = θR := by
    have := congrFun hx 1
    simpa [affineMap, f] using this
  have hx2 : x 3 * x 1 + x 4 * x 2 = 1 := by
    have := congrFun hx 2
    simpa [affineMap, f] using this
  have hd_lin : x 0 = x 3 * XR + x 4 * θR := by
    calc
      x 0 = x 0 * 1 := (mul_one _).symm
      _ = x 0 * (x 3 * x 1 + x 4 * x 2) := by rw [hx2]
      _ = x 3 * (x 0 * x 1) + x 4 * (x 0 * x 2) := by ring
      _ = x 3 * XR + x 4 * θR := by rw [hx0, hx1]
  obtain ⟨dp, dq, hdpq⟩ := integral_repr_A (x 0).2
  obtain ⟨up, uq, hupq⟩ := integral_repr_A (x 1).2
  obtain ⟨vp, vq, hvpq⟩ := integral_repr_A (x 2).2
  obtain ⟨ap, aq, hapq⟩ := integral_repr_A (x 3).2
  obtain ⟨bp, bq, hbpq⟩ := integral_repr_A (x 4).2
  have hduL : ((x 0 : L) * (x 1 : L)) = algebraMap A L Polynomial.X := by
    exact congrArg Subtype.val hx0
  rw [hdpq, hupq] at hduL
  have hdu_eq : algebraMap A L (dp * up + dq * uq * g) +
      algebraMap A L (dp * uq + dq * up) * θ =
      algebraMap A L Polynomial.X + algebraMap A L 0 * θ := by
    simp only [map_add, map_mul, map_zero, zero_mul, add_zero]
    have hθ2 := θ_sq_A
    linear_combination hduL - (algebraMap A L dq * algebraMap A L uq) * hθ2
  have ⟨hdu1, hdu2⟩ := unique_repr_A hdu_eq
  have hnorm : (dp ^ 2 - dq ^ 2 * g) * (up ^ 2 - uq ^ 2 * g) = Polynomial.X ^ 2 := by
    calc
      (dp ^ 2 - dq ^ 2 * g) * (up ^ 2 - uq ^ 2 * g)
          = (dp * up + dq * uq * g) ^ 2 - (dp * uq + dq * up) ^ 2 * g := by ring
      _ = Polynomial.X ^ 2 - 0 ^ 2 * g := by rw [hdu1, hdu2]
      _ = Polynomial.X ^ 2 := by ring
  have hX2_ne : (Polynomial.X ^ 2 : A) ≠ 0 := pow_ne_zero 2 Polynomial.X_ne_zero
  have hNd_le : (dp ^ 2 - dq ^ 2 * g).natDegree ≤ 2 := by
    have hle := Polynomial.natDegree_le_of_dvd ⟨up ^ 2 - uq ^ 2 * g, hnorm.symm⟩ hX2_ne
    rwa [Polynomial.natDegree_X_pow] at hle
  have hdq0 : dq = 0 := by
    by_contra hdq_ne
    have hdeg_q : (dq ^ 2 * g).natDegree = 2 * dq.natDegree + 3 := by
      rw [Polynomial.natDegree_mul (pow_ne_zero 2 hdq_ne) g_ne_zero,
        Polynomial.natDegree_pow, g_natDegree]
    by_cases hdp0 : dp = 0
    · rw [hdp0, zero_pow (by norm_num), zero_sub, Polynomial.natDegree_neg, hdeg_q] at hNd_le
      omega
    · have hdeg_p : (dp ^ 2).natDegree = 2 * dp.natDegree := Polynomial.natDegree_pow dp 2
      have hne : (dp ^ 2).natDegree ≠ (dq ^ 2 * g).natDegree := by omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt hlt, hdeg_q] at hNd_le
        omega
      · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hgt] at hNd_le
        omega
  have hdp_linL : (x 0 : L) = (x 3 : L) * algebraMap A L Polynomial.X + (x 4 : L) * θ := by
    exact congrArg Subtype.val hd_lin
  rw [hdpq, hdq0, hapq, hbpq, map_zero, zero_mul, add_zero] at hdp_linL
  have hlin_eq : algebraMap A L dp + algebraMap A L 0 * θ =
      algebraMap A L (ap * Polynomial.X + bq * g) +
        algebraMap A L (aq * Polynomial.X + bp) * θ := by
    simp only [map_add, map_mul, map_zero, zero_mul, add_zero]
    have hθ2 := θ_sq_A
    linear_combination hdp_linL + algebraMap A L bq * hθ2
  have hdp_eq : dp = ap * Polynomial.X + bq * g := (unique_repr_A hlin_eq).1
  have hdp_eval0 : dp.eval 0 = 0 := by
    rw [hdp_eq]
    simp [g_eval_zero]
  have hdvL : (x 0 : L) * (x 2 : L) = θ := by
    exact congrArg Subtype.val hx1
  rw [hdpq, hdq0, hvpq, map_zero, zero_mul, add_zero] at hdvL
  have hdv_eq : algebraMap A L (dp * vp) + algebraMap A L (dp * vq) * θ =
      algebraMap A L 0 + algebraMap A L 1 * θ := by
    simp only [map_mul, map_zero, map_one, zero_add, one_mul]
    linear_combination hdvL
  have hdpvq : dp * vq = 1 := (unique_repr_A hdv_eq).2
  have heval1 := congrArg (Polynomial.eval 0) hdpvq
  simp [hdp_eval0] at heval1

lemma disproof : ¬ (type_of% @OMA.S_mo_315258.main) := by
  intro h
  exact not_surjective_R (h ℂ 5 3 f surjective_of_pid R)

end MO315258Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315258.main) :=
  MO315258Disproof.disproof
