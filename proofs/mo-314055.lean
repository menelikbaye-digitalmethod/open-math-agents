import OMAStatements.S_mo_314055

open MvPolynomial TensorProduct

namespace OMA.P_mo_314055

lemma isUnit_of_eval_ne_zero {σ : Type} [Finite σ] (p : MvPolynomial σ ℂ)
    (h : ∀ x, eval x p ≠ 0) : IsUnit p := by
  by_contra hp
  obtain ⟨m, hm, hpm⟩ := exists_max_ideal_of_mem_nonunits hp
  obtain ⟨x, rfl⟩ := (isMaximal_iff_eq_vanishingIdeal_singleton).1 hm
  exact h x (hpm x rfl)

lemma isOpenMap_comap {σ τ : Type} [Fintype σ] [DecidableEq σ] [Finite τ] (e : σ ≃ τ)
    (F : σ → MvPolynomial τ ℂ)
    (h : IsUnit (Matrix.of fun i j : σ => pderiv (e j) (F i)).det) :
    IsOpenMap (PrimeSpectrum.comap
      (aeval F : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ).toRingHom) := by
  let S := MvPolynomial σ ℂ
  let T := MvPolynomial τ ℂ
  let φ : S →ₐ[ℂ] T := aeval F
  let : Algebra S T := φ.toRingHom.toAlgebra
  have : IsScalarTower ℂ S T := IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  have hbij : Function.Bijective (KaehlerDifferential.mapBaseChange ℂ S T) := by
    let b : Module.Basis σ T (T ⊗[S] Ω[S⁄ℂ]) :=
      (KaehlerDifferential.mvPolynomialBasis ℂ σ).baseChange T
    let b' : Module.Basis σ T Ω[T⁄ℂ] :=
      (KaehlerDifferential.mvPolynomialBasis ℂ τ).reindex e.symm
    have hM : LinearMap.toMatrix b b' (KaehlerDifferential.mapBaseChange ℂ S T) =
        (Matrix.of fun i j : σ => pderiv (e j) (F i)).transpose := by
      refine Matrix.ext fun i j => ?_
      have hF : algebraMap S T (X j) = F j := by
        rw [RingHom.algebraMap_toAlgebra]; exact aeval_X F j
      have hD : KaehlerDifferential.mapBaseChange ℂ S T
          (1 ⊗ₜ[S] KaehlerDifferential.D ℂ S (X j)) = KaehlerDifferential.D ℂ T (F j) := by
        rw [KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D, hF]
      simp only [LinearMap.toMatrix_apply, b, b', Module.Basis.baseChange_apply,
        KaehlerDifferential.mvPolynomialBasis_apply, Module.Basis.repr_reindex_apply, Equiv.symm_symm,
        Matrix.transpose_apply, Matrix.of_apply]
      exact (congrArg (fun y => (KaehlerDifferential.mvPolynomialBasis ℂ τ).repr y (e i)) hD).trans
        (KaehlerDifferential.mvPolynomialBasis_repr_apply ℂ τ (F j) (e i))
    have hu : IsUnit (LinearMap.toMatrix b b' (KaehlerDifferential.mapBaseChange ℂ S T)).det := by
      rw [hM, Matrix.det_transpose]; exact h
    have := (LinearEquiv.ofIsUnitDet hu).bijective
    exact this
  have : Algebra.FormallySmooth S T := by
    rw [Algebra.formallySmooth_iff]
    constructor
    · have : Subsingleton Ω[T⁄S] := by
        refine ⟨fun x y => ?_⟩
        have key : ∀ z : Ω[T⁄S], z = 0 := by
          intro z
          obtain ⟨w, rfl⟩ := KaehlerDifferential.map_surjective ℂ S T z
          obtain ⟨v, rfl⟩ := hbij.2 w
          exact (KaehlerDifferential.exact_mapBaseChange_map ℂ S T _).2 ⟨v, rfl⟩
        rw [key x, key y]
      infer_instance
    · refine ⟨fun x y => ?_⟩
      have key : ∀ z : Algebra.H1Cotangent S T, z = 0 := by
        intro z
        have h1 : Algebra.H1Cotangent.δ ℂ S T z = 0 := by
          apply hbij.1
          rw [map_zero]
          exact (Algebra.H1Cotangent.exact_δ_mapBaseChange ℂ S T _).2 ⟨z, rfl⟩
        obtain ⟨w, rfl⟩ := (Algebra.H1Cotangent.exact_map_δ ℂ S T z).1 h1
        have : Subsingleton (Algebra.H1Cotangent ℂ T) :=
          Algebra.FormallySmooth.subsingleton_h1Cotangent
        rw [Subsingleton.elim w 0, map_zero]
      rw [key x, key y]
  have : Algebra.FinitePresentation S T :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation ℂ S T
  have : Algebra.Smooth S T := ⟨inferInstance, inferInstance⟩
  exact PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation

/-- The closed point of the prime spectrum attached to a point of affine space. -/
noncomputable def pt {n : ℕ} (x : Fin n → ℂ) : PrimeSpectrum (MvPolynomial (Fin n) ℂ) :=
  ⟨RingHom.ker (eval x), RingHom.ker_isPrime _⟩

lemma pt_mem_zeroLocus {n : ℕ} (x : Fin n → ℂ) (S : Set (MvPolynomial (Fin n) ℂ)) :
    pt x ∈ PrimeSpectrum.zeroLocus S ↔ ∀ p ∈ S, eval x p = 0 := by
  rw [PrimeSpectrum.mem_zeroLocus]
  exact Iff.rfl

lemma eval_aeval {n : ℕ} (F : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ)
    (p : MvPolynomial (Fin n) ℂ) :
    eval x (aeval F p) = eval (OMA.S_mo_314055.polyMap F x) p := by
  have : (eval x).comp (aeval F : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom
      = eval (OMA.S_mo_314055.polyMap F x) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simp [OMA.S_mo_314055.polyMap]
  exact RingHom.congr_fun this p

lemma comap_pt {n : ℕ} (F : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    PrimeSpectrum.comap (aeval F : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom
      (pt x) = pt (OMA.S_mo_314055.polyMap F x) := by
  ext p
  change eval x (aeval F p) = 0 ↔ eval (OMA.S_mo_314055.polyMap F x) p = 0
  rw [eval_aeval]

lemma pt_injective {n : ℕ} {x y : Fin n → ℂ} (h : pt x = pt y) : x = y := by
  funext i
  have h1 : (X i - C (x i) : MvPolynomial (Fin n) ℂ) ∈ (pt x).asIdeal := by
    change eval x (X i - C (x i)) = 0
    simp
  rw [h] at h1
  have h2 : eval y (X i - C (x i) : MvPolynomial (Fin n) ℂ) = 0 := h1
  simp only [map_sub, eval_X, eval_C] at h2
  exact (sub_eq_zero.1 h2).symm

lemma isClosed_pt {n : ℕ} (x : Fin n → ℂ) : IsClosed ({pt x} : Set (PrimeSpectrum _)) := by
  rw [PrimeSpectrum.isClosed_singleton_iff_isMaximal]
  exact RingHom.ker_isMaximal_of_surjective _ fun c => ⟨C c, eval_C c⟩

lemma exists_pt_of_isClosed {n : ℕ} (q : PrimeSpectrum (MvPolynomial (Fin n) ℂ))
    (hq : IsClosed ({q} : Set (PrimeSpectrum _))) : ∃ x, q = pt x := by
  rw [PrimeSpectrum.isClosed_singleton_iff_isMaximal] at hq
  obtain ⟨x, hx⟩ := (isMaximal_iff_eq_vanishingIdeal_singleton).1 hq
  refine ⟨x, PrimeSpectrum.ext ?_⟩
  rw [hx]
  ext p
  change p ∈ vanishingIdeal ℂ {x} ↔ eval x p = 0
  simp [mem_vanishingIdeal_iff]

end OMA.P_mo_314055

open OMA.P_mo_314055 in
theorem OMA.solution : type_of% @OMA.S_mo_314055.main := by
  intro n _ F hJ U hU
  obtain ⟨S, hS⟩ := hU
  have hu : IsUnit (Matrix.of fun i j : Fin n => pderiv ((Equiv.refl (Fin n)) j) (F i)).det :=
    isUnit_of_eval_ne_zero _ hJ
  have hopen := isOpenMap_comap (Equiv.refl (Fin n)) F hu
  have hUmem : ∀ x, x ∈ U ↔ pt x ∈ (PrimeSpectrum.zeroLocus S)ᶜ := by
    intro x
    rw [Set.mem_compl_iff, pt_mem_zeroLocus, ← not_iff_not, not_not]
    have : x ∈ Uᶜ ↔ ∀ p ∈ S, eval x p = 0 := by rw [hS]; exact Iff.rfl
    rw [← this, Set.mem_compl_iff]
  have hUo : IsOpen ((PrimeSpectrum.zeroLocus S)ᶜ : Set (PrimeSpectrum (MvPolynomial (Fin n) ℂ))) :=
    (PrimeSpectrum.isClosed_zeroLocus S).isOpen_compl
  have hWo := hopen _ hUo
  obtain ⟨T, hT⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus _).1 hWo.isClosed_compl
  refine ⟨T, ?_⟩
  ext y
  change y ∉ _ ↔ ∀ p ∈ T, eval y p = 0
  rw [← pt_mem_zeroLocus, ← hT, Set.mem_compl_iff, not_iff_not]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨pt x, (hUmem x).1 hx, comap_pt F x⟩
  · rintro ⟨q, hq, hqy⟩
    have hne : (((PrimeSpectrum.zeroLocus S)ᶜ : Set (PrimeSpectrum (MvPolynomial (Fin n) ℂ))) ∩
        PrimeSpectrum.comap (aeval F : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom
          ⁻¹' {pt y}).Nonempty := ⟨q, hq, hqy⟩
    have hlc := hUo.isLocallyClosed.inter
      ((isClosed_pt y).preimage (PrimeSpectrum.continuous_comap
        (aeval F : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom)).isLocallyClosed
    obtain ⟨q', ⟨hq'U, hq'y⟩, hq'c⟩ := nonempty_inter_closedPoints hne hlc
    obtain ⟨x, rfl⟩ := exists_pt_of_isClosed q' hq'c
    refine ⟨x, (hUmem x).2 hq'U, ?_⟩
    have h3 : PrimeSpectrum.comap _ (pt x) = pt y := hq'y
    rw [comap_pt] at h3
    exact pt_injective h3
