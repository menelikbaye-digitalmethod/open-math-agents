import OMAStatements.S_mo_416564

namespace OMA.S_mo_416564

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

private theorem span_criterion :
    Residually K A ↔ ∀ (a : A) (b : K → A),
      Ideal.span (Set.range fun c : K ↦ 1 - (a - algebraMap K A c) * b c) = ⊤ := by
  classical
  constructor
  · intro h a b
    by_contra hproper
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hproper
    let f := Ideal.Quotient.mkₐ K m
    obtain ⟨c, hc⟩ := (h m hm).2 (f a)
    have hz : f (1 - (a - algebraMap K A c) * b c) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span ⟨c, rfl⟩))
    simp only [map_one, map_sub, map_mul, f.commutes, ← hc, sub_self, zero_mul, sub_zero,
      one_ne_zero] at hz
  · intro h m hm
    let := Ideal.Quotient.field m
    let f := Ideal.Quotient.mkₐ K m
    refine ⟨(algebraMap K (A ⧸ m)).injective, ?_⟩
    intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective K m y
    change ∃ c, algebraMap K (A ⧸ m) c = f a
    by_contra hmissing
    choose b hb using fun c : K ↦
      Ideal.Quotient.mkₐ_surjective K m ((f a - algebraMap K (A ⧸ m) c)⁻¹)
    apply hm.ne_top
    apply top_unique
    rw [← h a b]
    apply Ideal.span_le.mpr
    rintro _ ⟨c, rfl⟩
    have hne : f a - algebraMap K (A ⧸ m) c ≠ 0 :=
      sub_ne_zero.mpr fun he ↦ hmissing ⟨c, he.symm⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change f (1 - (a - algebraMap K A c) * b c) = 0
    rw [map_sub, map_one, map_mul, map_sub, f.commutes, hb, mul_inv_cancel₀ hne, sub_self]

/-- A positive-dimensional Noether normalization forces every irreducible polynomial
over the scalar field to have a root when all maximal residues are rational. -/
private theorem algClosed_of_normalization {n : ℕ}
    (g : MvPolynomial (Fin (n + 1)) K →ₐ[K] A) (hinj : Function.Injective g)
    (hfin : g.Finite) (hres : Residually K A) : IsAlgClosed K := by
  apply IsAlgClosed.of_exists_root K
  intro p _ hp
  let x : MvPolynomial (Fin (n + 1)) K := MvPolynomial.X 0
  let specialize := MvPolynomial.aeval (R := K) (fun _ : Fin (n + 1) ↦ Polynomial.X (R := K))
  have hnon : ¬ IsUnit (Polynomial.aeval x p) := by
    intro hu
    apply hp.not_isUnit
    have hu' := hu.map specialize
    rwa [← Polynomial.aeval_algHom_apply, show specialize x = Polynomial.X from
      MvPolynomial.aeval_X _ _, Polynomial.aeval_X_left_apply] at hu'
  have hlocal : IsLocalHom g.toRingHom := hfin.to_isIntegral.isLocalHom hinj
  have hnon' : g (Polynomial.aeval x p) ∈ nonunits A :=
    fun hu ↦ hnon (hlocal.map_nonunit _ hu)
  obtain ⟨m, hm, hmem⟩ := exists_max_ideal_of_mem_nonunits hnon'
  let q := Ideal.Quotient.mkₐ K m
  let e := AlgEquiv.ofBijective (Algebra.ofId K (A ⧸ m)) (hres m hm)
  let f := (e.symm.toAlgHom.comp q).comp g
  refine ⟨f x, ?_⟩
  change Polynomial.aeval (f x) p = 0
  rw [Polynomial.aeval_algHom_apply]
  have hz : q (g (Polynomial.aeval x p)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  change e.symm (q (g (Polynomial.aeval x p))) = 0
  rw [hz, map_zero]

private theorem finite_of_residually [Algebra.FiniteType K A] (hres : Residually K A)
    (hK : ¬ IsAlgClosed K) : Module.Finite K A := by
  cases subsingleton_or_nontrivial A with
  | inl h =>
    exact Module.Finite.of_surjective (Algebra.linearMap K A)
      (fun a ↦ ⟨0, Subsingleton.elim _ a⟩)
  | inr h =>
    obtain ⟨n, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg K A
    cases n with
    | zero =>
      have hC : Function.Surjective (algebraMap K (MvPolynomial (Fin 0) K)) :=
        (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).symm.surjective
      apply RingHom.finite_algebraMap.mp
      have heq : g.toRingHom.comp (algebraMap K _) = algebraMap K A :=
        RingHom.ext g.commutes
      rw [← heq]
      exact RingHom.Finite.comp hfin (RingHom.Finite.of_surjective _ hC)
    | succ n => exact (hK (algClosed_of_normalization g hinj hfin hres)).elim

private theorem split_reduction [IsArtinianRing A] (hres : Residually K A) :
    ∃ n : ℕ, Nonempty ((A ⧸ nilradical A) ≃ₐ[K] (Fin n → K)) := by
  classical
  let := Fintype.ofFinite (MaximalSpectrum A)
  let residueEquiv (m : MaximalSpectrum A) : (A ⧸ m.asIdeal) ≃ₐ[K] K :=
    (AlgEquiv.ofBijective (Algebra.ofId K _) (hres m.asIdeal m.isMaximal)).symm
  let e := ((IsArtinianRing.quotNilradicalEquivPi A).restrictScalars K).trans
    (AlgEquiv.piCongrRight residueEquiv)
  exact ⟨_, ⟨e.trans
    (AlgEquiv.piCongrLeft' K (fun _ : MaximalSpectrum A ↦ K) (Fintype.equivFin _))⟩⟩

private theorem residually_of_split {n : ℕ}
    (e : (A ⧸ nilradical A) ≃ₐ[K] (Fin n → K)) : Residually K A := by
  classical
  intro m hm
  let := Ideal.Quotient.field m
  let q := Ideal.Quotient.factorₐ K (nilradical_le_prime m)
  let f := q.comp e.symm.toAlgHom
  refine ⟨(algebraMap K (A ⧸ m)).injective, ?_⟩
  intro y
  obtain ⟨v, hv⟩ : ∃ v : Fin n → K, f v = y :=
    (Ideal.Quotient.factor_surjective (nilradical_le_prime m)).comp e.symm.surjective y
  have hz : ∏ i : Fin n, (v - algebraMap K (Fin n → K) (v i)) = 0 := by
    ext j
    simp only [Finset.prod_apply, Pi.sub_apply, Pi.algebraMap_apply, Algebra.algebraMap_self_apply,
      Pi.zero_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
  have hprod := congrArg f hz
  rw [map_prod, map_zero] at hprod
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hprod
  rw [map_sub, f.commutes, hv, sub_eq_zero] at hi
  exact ⟨v i, hi.symm⟩

private theorem finite_type_criterion [Algebra.FiniteType K A] :
    Residually K A ↔ IsAlgClosed K ∨
      ∃ n : ℕ, Nonempty ((A ⧸ nilradical A) ≃ₐ[K] (Fin n → K)) := by
  constructor
  · intro h
    by_cases hK : IsAlgClosed K
    · exact Or.inl hK
    · have := (Module.finite_iff_isArtinianRing K A).mp (finite_of_residually h hK)
      exact Or.inr (split_reduction h)
  · rintro (hK | ⟨n, ⟨e⟩⟩)
    · intro m hm
      let := Ideal.Quotient.field m
      have := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
      exact IsAlgClosed.algebraMap_bijective_of_isIntegral
    · exact residually_of_split e

end OMA.S_mo_416564

theorem OMA.solution : type_of% @OMA.S_mo_416564.main := by
  intro K A _ _ _
  exact ⟨OMA.S_mo_416564.span_criterion, fun _ ↦ OMA.S_mo_416564.finite_type_criterion⟩
