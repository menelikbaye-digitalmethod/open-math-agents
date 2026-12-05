import OMAStatements.S_mo_203187

open CategoryTheory AlgebraicGeometry Limits
open scoped TensorProduct

namespace OMA.S_mo_203187_Proof

universe u

private lemma sum_pow_char_of_prime {R ι : Type*} [CommRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [(Fact.out : p.Prime).ne_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char, ih]

private lemma linearIndepOn_pow_of_isDomain_tensor_algebraicClosure
    (K A : Type u) [Field K] [CommRing A] [Algebra K A] [IsDomain A]
    [IsDomain (A ⊗[K] AlgebraicClosure K)]
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∀ s : Finset (FractionRing A),
      LinearIndepOn K _root_.id (s : Set (FractionRing A)) →
      LinearIndepOn K (· ^ p) (s : Set (FractionRing A)) := by
  classical
  intro s hs
  let L := FractionRing A
  let K' := AlgebraicClosure K
  have hp : p.Prime := Fact.out
  have hcharK' : CharP K' p :=
    CharP.of_ringHom_of_ne_zero (algebraMap K K') p hp.ne_zero
  have hcharAK' : CharP (A ⊗[K] K') p :=
    CharP.of_ringHom_of_ne_zero (algebraMap K (A ⊗[K] K')) p hp.ne_zero
  have hmk' : ∀ x : s, ∃ a : A, ∃ b : nonZeroDivisors A,
      IsLocalization.mk' L a b = (x : L) := fun x ↦
    let ⟨⟨a, b⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) (x : L)
    ⟨a, b, h⟩
  choose num den hden using hmk'
  let b : nonZeroDivisors A := ∏ x : s, den x
  let g : s → A := fun x ↦ num x * ∏ y ∈ Finset.univ.erase x, (den y : A)
  have hb_ne : (b : A) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hbL_ne : algebraMap A L (b : A) ≠ 0 := by
    intro h
    exact hb_ne (IsFractionRing.injective A L (h.trans (map_zero _).symm))
  have hg_eq : ∀ x : s, algebraMap A L (g x) = algebraMap A L (b : A) * (x : L) := by
    intro x
    have hprod : (b : A) = (den x : A) * ∏ y ∈ Finset.univ.erase x, (den y : A) := by
      change (↑(∏ y : s, den y) : A) = _
      rw [Submonoid.coe_finsetProd, ← Finset.mul_prod_erase Finset.univ (fun y : s ↦ (den y : A))
        (Finset.mem_univ x)]
    have hspec : (x : L) * algebraMap A L (den x : A) = algebraMap A L (num x) := by
      rw [← hden x]
      exact IsLocalization.mk'_spec L (num x) (den x)
    calc
      algebraMap A L (g x)
          = algebraMap A L (num x) * algebraMap A L (∏ y ∈ Finset.univ.erase x, (den y : A)) := by
            simp [g]
      _ = ((x : L) * algebraMap A L (den x : A)) *
            algebraMap A L (∏ y ∈ Finset.univ.erase x, (den y : A)) := by rw [← hspec]
      _ = (algebraMap A L (den x : A) * algebraMap A L (∏ y ∈ Finset.univ.erase x, (den y : A))) *
            (x : L) := by ring
      _ = algebraMap A L (b : A) * (x : L) := by rw [← map_mul, ← hprod]
  have hg_li : LinearIndependent K g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcL : ∑ x : s, c x • (x : L) = 0 := by
      have h0 : algebraMap A L (∑ x : s, c x • g x) = 0 := by rw [hc, map_zero]
      have h1 : algebraMap A L (b : A) * ∑ x : s, c x • (x : L) = 0 := by
        rw [Finset.mul_sum]
        convert h0 using 1
        rw [map_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [Algebra.smul_def, map_mul, hg_eq x, ← IsScalarTower.algebraMap_apply K A L]
        ring
      exact (mul_eq_zero.mp h1).resolve_left hbL_ne
    exact Fintype.linearIndependent_iff.mp hs c hcL
  change LinearIndependent K (fun x : s ↦ (x : L) ^ p)
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcA : ∑ x : s, c x • g x ^ p = 0 := by
    apply IsFractionRing.injective A L
    rw [map_zero, map_sum]
    have h1 : (algebraMap A L (b : A)) ^ p * ∑ x : s, c x • (x : L) ^ p = 0 := by
      rw [hc, mul_zero]
    rw [Finset.mul_sum] at h1
    convert h1 using 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Algebra.smul_def, map_mul, map_pow, ← IsScalarTower.algebraMap_apply K A L, hg_eq x,
      mul_pow, Algebra.smul_def]
    ring
  have hd_exists : ∀ x : s, ∃ d : K', d ^ p = algebraMap K K' (c x) := by
    intro x
    let poly : Polynomial K' := Polynomial.X ^ p - Polynomial.C (algebraMap K K' (c x))
    have hdeg : poly.degree ≠ 0 := by
      have hnat : poly.natDegree = p := by
        simp [poly]
      rw [Polynomial.degree_eq_natDegree (by
        intro h0
        have := congrArg Polynomial.natDegree h0
        rw [hnat, Polynomial.natDegree_zero] at this
        exact hp.ne_zero this), hnat]
      exact_mod_cast hp.ne_zero
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_root poly hdeg
    refine ⟨d, ?_⟩
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hd
    exact hd
  choose d hd using hd_exists
  let z : A ⊗[K] K' := ∑ x : s, g x ⊗ₜ[K] d x
  have hzp : z ^ p = 0 := by
    change (∑ x : s, g x ⊗ₜ[K] d x) ^ p = 0
    rw [sum_pow_char_of_prime p]
    have hterm : ∀ x : s, (g x ⊗ₜ[K] d x) ^ p = (c x • g x ^ p) ⊗ₜ[K] (1 : K') := by
      intro x
      rw [Algebra.TensorProduct.tmul_pow, hd x]
      have h1 : algebraMap K K' (c x) = c x • (1 : K') := by
        rw [Algebra.smul_def, mul_one]
      rw [h1, ← TensorProduct.smul_tmul]
    simp_rw [hterm, ← TensorProduct.sum_tmul, hcA, TensorProduct.zero_tmul]
  have hz : z = 0 := isNilpotent_iff_eq_zero.mp ⟨p, hzp⟩
  let B := Module.Basis.extend hg_li.linearIndepOn_id
  have hmem : ∀ x : s, g x ∈ hg_li.linearIndepOn_id.extend (Set.subset_univ _) :=
    fun x ↦ hg_li.linearIndepOn_id.subset_extend (Set.subset_univ _) ⟨x, rfl⟩
  intro x
  let ix : hg_li.linearIndepOn_id.extend (Set.subset_univ _) := ⟨g x, hmem x⟩
  let φ : A ⊗[K] K' →ₗ[K] K' :=
    (TensorProduct.lid K K').toLinearMap.comp (LinearMap.rTensor K' (B.coord ix))
  have hφ_tmul : ∀ (a : A) (k : K'), φ (a ⊗ₜ[K] k) = B.coord ix a • k := by
    intro a k
    simp [φ]
  have hφz : φ z = 0 := by rw [hz, map_zero]
  have hφsum : φ z = d x := by
    dsimp [z]
    rw [map_sum]
    simp_rw [hφ_tmul]
    rw [Finset.sum_eq_single x]
    · have hB : g x = B ix := (Module.Basis.extend_apply_self _ ix).symm
      rw [hB, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, one_smul]
    · intro y _ hyx
      let iy : hg_li.linearIndepOn_id.extend (Set.subset_univ _) := ⟨g y, hmem y⟩
      have hB : g y = B iy := (Module.Basis.extend_apply_self _ iy).symm
      have hne : ix ≠ iy := fun h ↦ hyx (hg_li.injective (congrArg Subtype.val h).symm)
      rw [hB, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hne,
        zero_smul]
    · intro hx
      exact (hx (Finset.mem_univ x)).elim
  have hdx : d x = 0 := hφsum.symm.trans hφz
  have hcx : algebraMap K K' (c x) = 0 := by
    rw [← hd x, hdx, zero_pow hp.ne_zero]
  exact (algebraMap K K').injective (hcx.trans (map_zero _).symm)

private lemma isSmoothAt_bot_of_isDomain_of_isDomain_tensor
    (K A : Type u) [Field K] [CommRing A] [Algebra K A] [IsDomain A]
    [Algebra.FiniteType K A] [IsDomain (A ⊗[K] AlgebraicClosure K)] :
    Algebra.IsSmoothAt K (⊥ : Ideal A) := by
  have : Algebra.EssFiniteType A (FractionRing A) :=
    Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors A)
  have : Algebra.EssFiniteType K (FractionRing A) :=
    Algebra.EssFiniteType.comp K A (FractionRing A)
  have hfs : Algebra.FormallySmooth K (FractionRing A) := by
    obtain _ | ⟨p, hp, hpk⟩ := CharP.exists' K
    · exact Algebra.FormallySmooth.of_perfectField
    · have : ExpChar K p := .prime hp.out
      have : CharP (FractionRing A) p :=
        CharP.of_ringHom_of_ne_zero (algebraMap K (FractionRing A)) p hp.out.ne_zero
      obtain ⟨t, ht, hsep⟩ :=
        exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow_of_essFiniteType
          (k := K) (K := FractionRing A) p hp.out
          (linearIndepOn_pow_of_isDomain_tensor_algebraicClosure K A p)
      have : Algebra.IsSeparable
          (IntermediateField.adjoin K (Set.range ((↑) : t → FractionRing A)))
          (FractionRing A) := by
        convert! hsep <;> simp
      exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable ht.1
  have : IsLocalization (nonZeroDivisors A) (Localization.AtPrime (⊥ : Ideal A)) := by
    simpa [Ideal.primeCompl_bot] using Localization.isLocalization (M := (⊥ : Ideal A).primeCompl)
  exact Algebra.FormallySmooth.of_equiv
    ((IsLocalization.algEquiv (nonZeroDivisors A) (FractionRing A)
      (Localization.AtPrime (⊥ : Ideal A))).restrictScalars K)

private lemma geometricallyReduced_comp_of_isOpenImmersion
    {U X S : Scheme.{u}} (f : U ⟶ X) (g : X ⟶ S)
    [IsOpenImmersion f] [GeometricallyReduced g] :
    GeometricallyReduced (f ≫ g) := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun L _ y ↦ ?_⟩
  have : IsReduced (pullback g y) :=
    GeometricallyReduced.geometrically_isReduced _ _ _ (.of_hasPullback g y)
  let i : pullback (f ≫ g) y ⟶ pullback g y :=
    (pullbackRightPullbackFstIso g y f).inv ≫ pullback.snd f (pullback.fst g y)
  exact isReduced_of_isOpenImmersion i

end OMA.S_mo_203187_Proof

theorem OMA.solution : type_of% @OMA.S_mo_203187.main := by
  intro K _ X sX hAff hFT hGI
  have : IsAffine X := hAff
  have : LocallyOfFiniteType sX := hFT
  have : GeometricallyIntegral sX := hGI
  let A : Type _ := Γ(X, ⊤)
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (X.isoSpec.inv ≫ sX)
  algebraize [φ.hom]
  have : LocallyOfFiniteType (Spec.map φ) := by
    rw [hφ]
    infer_instance
  have hFT_A : Algebra.FiniteType K A :=
    RingHom.finiteType_algebraMap.mp (HasRingHomProperty.Spec_iff.mp ‹LocallyOfFiniteType (Spec.map φ)›)
  have : Algebra.FiniteType K A := hFT_A
  have : Algebra.FinitePresentation K A :=
    Algebra.FinitePresentation.of_finiteType.mp hFT_A
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton sX
  have : IsIntegral (Spec (.of A)) := IsIntegral.of_isIso X.isoSpec.hom
  have : IsDomain A := (affine_isIntegral_iff (.of A)).mp ‹IsIntegral (Spec (.of A))›
  have : IsDomain (A ⊗[K] AlgebraicClosure K) := by
    let y : Spec (.of (AlgebraicClosure K)) ⟶ Spec (.of K) :=
      Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
    have : IsIntegral (pullback sX y) :=
      GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback sX y)
    let e₁ : pullback sX y ⟶ pullback (Spec.map φ) y :=
      pullback.map sX y (Spec.map φ) y X.isoSpec.hom (𝟙 _) (𝟙 _) (by simp [hφ]) (by simp)
    have : IsIntegral (pullback (Spec.map φ) y) := IsIntegral.of_isIso e₁
    have hφ_eq : Spec.map φ = Spec.map (CommRingCat.ofHom (algebraMap K A)) := rfl
    let e₂ : pullback (Spec.map φ) y ≅ Spec (.of (A ⊗[K] AlgebraicClosure K)) :=
      pullback.congrHom hφ_eq rfl ≪≫ pullbackSpecIso K A (AlgebraicClosure K)
    have : IsIntegral (Spec (.of (A ⊗[K] AlgebraicClosure K))) := IsIntegral.of_isIso e₂.hom
    exact (affine_isIntegral_iff (.of (A ⊗[K] AlgebraicClosure K))).mp inferInstance
  have : Algebra.IsSmoothAt K (⊥ : Ideal A) :=
    OMA.S_mo_203187_Proof.isSmoothAt_bot_of_isDomain_of_isDomain_tensor K A
  obtain ⟨g, hg0, hsm⟩ := Algebra.IsSmoothAt.exists_notMem_smooth K (⊥ : Ideal A)
  have hg_ne : g ≠ 0 := by simpa [Ideal.mem_bot] using hg0
  let Af := Localization.Away g
  let X' : Scheme := Spec (.of Af)
  let sX' : X' ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K Af))
  let ι : X' ⟶ X := Spec.map (CommRingCat.ofHom (algebraMap A Af)) ≫ X.isoSpec.inv
  have hcomp : ι ≫ sX = sX' := by
    dsimp [ι, sX']
    rw [Category.assoc, ← hφ, ← Spec.map_comp]
    congr 1
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A Af))) :=
    IsOpenImmersion.of_isLocalization g
  have : IsOpenImmersion ι := inferInstance
  have : Nontrivial Af := by
    have hM : Submonoid.powers g ≤ nonZeroDivisors A := by
      rintro _ ⟨n, rfl⟩
      exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hg_ne)
    exact (IsLocalization.injective Af hM).nontrivial
  have : Nonempty X' := inferInstance
  have : Surjective (ι ≫ sX) := ⟨fun y ↦ ⟨Nonempty.some inferInstance, Subsingleton.elim _ _⟩⟩
  have : GeometricallyIrreducible (ι ≫ sX) := inferInstance
  have : GeometricallyReduced (ι ≫ sX) :=
    OMA.S_mo_203187_Proof.geometricallyReduced_comp_of_isOpenImmersion ι sX
  have : GeometricallyIntegral (ι ≫ sX) :=
    GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible (ι ≫ sX)
  have : GeometricallyIntegral sX' := hcomp ▸ inferInstance
  have : Smooth sX' :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr hsm)
  have : LocallyOfFiniteType sX' := inferInstance
  have : IsDominant ι := by
    rw [isDominant_iff, DenseRange]
    exact ι.isOpenEmbedding.isOpen_range.dense ⟨ι (Nonempty.some inferInstance), Set.mem_range_self _⟩
  refine ⟨X', sX', ι.toRationalMap, inferInstance, inferInstance, inferInstance, inferInstance, ?_,
    inferInstance⟩
  rw [Scheme.Hom.toRationalMap, ← Scheme.RationalMap.compHom_toRationalMap,
    Scheme.Hom.toPartialMap_compHom, hcomp]
