import OMAStatements.S_mo_79998

namespace OMA.S_mo_79998

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

universe u

variable (K L : Type u) [Field K] [Field L] [Algebra K L]

/-- The Galois component indexed by s sends x tensor y to x times s of y. -/
private noncomputable def component (s : L ≃ₐ[K] L) :
    L ⊗[K] L →ₐ[K] L :=
  (AlgHom.liftEquiv K L L L s.toAlgHom).restrictScalars K

private noncomputable def splitHom : L ⊗[K] L →ₐ[K] ((L ≃ₐ[K] L) → L) :=
  AlgHom.pi (component K L)

/-- The tensor product of the extension field with itself splits into its Galois components. -/
private theorem splitBijective [FiniteDimensional K L] [IsGalois K L] :
    Function.Bijective (splitHom K L) := by
  classical
  let := Fintype.ofFinite (L ≃ₐ[K] L)
  let c := component K L
  have hleft (s : L ≃ₐ[K] L) (x : L) : c s (x ⊗ₜ[K] (1 : L)) = x := by
    simp [c, component]
  have hsurj (s : L ≃ₐ[K] L) : Function.Surjective (c s) :=
    fun y => ⟨y ⊗ₜ[K] 1, hleft s y⟩
  let I (s : L ≃ₐ[K] L) := RingHom.ker (c s).toRingHom
  have hmax (s : L ≃ₐ[K] L) : (I s).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (hsurj s)
  have hcop : Pairwise (fun s t => IsCoprime (I s) (I t)) := by
    intro s t hst
    refine Ideal.isCoprime_of_isMaximal (fun h => hst ?_)
    ext x
    have hx : ((1 : L) ⊗ₜ[K] x) - (s x ⊗ₜ[K] (1 : L)) ∈ I s := by
      simp [I, c, component]
    rw [h] at hx
    symm
    simpa [I, c, component, sub_eq_zero] using hx
  have hsub : Function.Surjective (splitHom K L) := by
    intro y
    obtain ⟨z, hz⟩ := Ideal.exists_forall_sub_mem_ideal hcop
      (fun s => (y s) ⊗ₜ[K] (1 : L))
    refine ⟨z, funext fun s => ?_⟩
    have hs := hz s
    change (c s) z = y s
    simpa [I, map_sub, hleft, sub_eq_zero] using hs
  have hdim : Module.finrank K (L ⊗[K] L) =
      Module.finrank K ((L ≃ₐ[K] L) → L) := by
    rw [Module.finrank_tensorProduct, Module.finrank_pi_fintype]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank]
    rfl
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (splitHom K L).toLinearMap) hdim).2 hsub, hsub⟩

/-- The two copies of the field spectrum form a fiber product covered by the Galois components. -/
private noncomputable def doubleCoverIso [FiniteDimensional K L] [IsGalois K L] :
    (∐ fun _ : L ≃ₐ[K] L => Spec (CommRingCat.of L)) ≅
      pullback (fieldMap K L) (fieldMap K L) :=
  asIso (sigmaSpec (fun _ : L ≃ₐ[K] L => CommRingCat.of L)) ≪≫
    Scheme.Spec.mapIso
      (RingEquiv.ofBijective (splitHom K L).toRingHom (splitBijective K L)).toCommRingCatIso.op ≪≫
    (pullbackSpecIso K L L).symm

private noncomputable abbrev doubleCover [FiniteDimensional K L] [IsGalois K L] :
    (pullback (fieldMap K L) (fieldMap K L)).OpenCover :=
  (sigmaOpenCover (fun _ : L ≃ₐ[K] L => Spec (CommRingCat.of L))).pushforwardIso
    (doubleCoverIso K L).hom

private theorem doubleCover_fst [FiniteDimensional K L] [IsGalois K L] (s : L ≃ₐ[K] L) :
    (doubleCover K L).f s ≫ pullback.fst _ _ = 𝟙 _ := by
  change (Sigma.ι (fun _ : L ≃ₐ[K] L => Spec (CommRingCat.of L)) s ≫
    (doubleCoverIso K L).hom) ≫ pullback.fst _ _ = 𝟙 (Spec (CommRingCat.of L))
  simp only [doubleCoverIso, Iso.trans_hom, Category.assoc, asIso_hom, Functor.mapIso_hom,
    Iso.symm_hom, pullbackSpecIso_inv_fst, ι_sigmaSpec_assoc]
  change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (splitHom K L).toRingHom) ≫ Spec.map _ = _
  rw [← Spec.map_id, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext x
  change component K L s (x ⊗ₜ[K] (1 : L)) = x
  simp [component]

private theorem doubleCover_snd [FiniteDimensional K L] [IsGalois K L] (s : L ≃ₐ[K] L) :
    (doubleCover K L).f s ≫ pullback.snd _ _ = fieldAut K L s := by
  change (Sigma.ι (fun _ : L ≃ₐ[K] L => Spec (CommRingCat.of L)) s ≫
    (doubleCoverIso K L).hom) ≫ pullback.snd _ _ = fieldAut K L s
  simp only [doubleCoverIso, Iso.trans_hom, Category.assoc, asIso_hom, Functor.mapIso_hom,
    Iso.symm_hom, pullbackSpecIso_inv_snd, ι_sigmaSpec_assoc]
  change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (splitHom K L).toRingHom) ≫ Spec.map _ = _
  rw [fieldAut, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext x
  change component K L s ((1 : L) ⊗ₜ[K] x) = s x
  simp [component]

private theorem fieldMap_properties :
    Flat (fieldMap K L) ∧ Surjective (fieldMap K L) ∧ QuasiCompact (fieldMap K L) := by
  refine ⟨inferInstance, ⟨?_⟩, inferInstance⟩
  intro x
  exact ⟨⟨⊥, Ideal.isPrime_bot⟩, Subsingleton.elim _ _⟩

/-- A morphism over the extension that commutes with the Galois data descends to the base. -/
private theorem descends [FiniteDimensional K L] [IsGalois K L]
    {X Y : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of K)) (y : Y ⟶ Spec (CommRingCat.of K))
    (g : pullback x (fieldMap K L) ⟶ pullback y (fieldMap K L))
    (hg : g ≫ pullback.snd _ _ = pullback.snd _ _)
    (hgal : Equivariant K L x y g) :
    ∃ g₀ : X ⟶ Y, g₀ ≫ y = x ∧ pullback.fst _ _ ≫ g₀ = g ≫ pullback.fst _ _ := by
  let b := fieldMap K L
  let p := pullback.fst x b
  let q := pullback.snd x b
  let d : pullback p p ⟶ pullback b b :=
    pullback.lift (pullback.fst _ _ ≫ q) (pullback.snd _ _ ≫ q) (by
      simp only [Category.assoc, q, ← pullback.condition]
      simpa only [p, Category.assoc] using
        (pullback.condition_assoc (f := p) (g := p) x))
  have d_first : d ≫ pullback.fst b b = pullback.fst p p ≫ q :=
    pullback.lift_fst _ _ _
  have d_second : d ≫ pullback.snd b b = pullback.snd p p ≫ q :=
    pullback.lift_snd _ _ _
  have hkernel :
      pullback.fst p p ≫ g ≫ pullback.fst y b =
        pullback.snd p p ≫ g ≫ pullback.fst y b := by
    let 𝒰 := doubleCover K L
    refine Scheme.Cover.hom_ext (𝒰.pullback₁ d) _ _ fun s => ?_
    change L ≃ₐ[K] L at s
    let k := (𝒰.pullback₁ d).f s
    let l := 𝒰.pullbackHom d s
    have hcover : l ≫ 𝒰.f s = k ≫ d := 𝒰.pullbackHom_map d s
    have hfirst : k ≫ pullback.fst p p ≫ q = l := by
      calc
        _ = k ≫ d ≫ pullback.fst b b := by rw [d_first]
        _ = _ := by
          rw [← Category.assoc, ← hcover, Category.assoc, doubleCover_fst]
          exact Category.comp_id l
    have hsecond : k ≫ pullback.snd p p = k ≫ pullback.fst p p ≫
        galoisAction K L x s := by
      have hact₁ : galoisAction K L x s ≫ p = p :=
        pullback.lift_fst _ _ _
      have hact₂ : galoisAction K L x s ≫ q =
          q ≫ fieldAut K L s := pullback.lift_snd _ _ _
      apply pullback.hom_ext
      · change (k ≫ pullback.snd p p) ≫ p = (k ≫ pullback.fst p p ≫ _) ≫ p
        simp only [Category.assoc, hact₁]
        exact congrArg (fun t => k ≫ t) (pullback.condition (f := p) (g := p)).symm
      · change (k ≫ pullback.snd p p) ≫ q = (k ≫ pullback.fst p p ≫ _) ≫ q
        simp only [Category.assoc, hact₂]
        calc
          _ = k ≫ d ≫ pullback.snd b b := by rw [d_second]
          _ = l ≫ fieldAut K L s := by rw [← Category.assoc, ← hcover, Category.assoc,
            doubleCover_snd]
          _ = _ := by
            rw [← hfirst]
            exact Category.assoc _ _ _
    have hdrop : galoisAction K L x s ≫
        g ≫ pullback.fst y b = g ≫ pullback.fst y b := by
      rw [← Category.assoc, hgal s, Category.assoc, galoisAction, pullback.lift_fst]
    change k ≫ _ = k ≫ _
    symm
    calc
      _ = (k ≫ pullback.snd p p) ≫ g ≫ pullback.fst y b := (Category.assoc _ _ _).symm
      _ = _ := by rw [hsecond]; simp only [Category.assoc, hdrop]
  obtain ⟨hf, hs, hc⟩ := fieldMap_properties K L
  let : Flat b := hf
  let : Surjective b := hs
  let : QuasiCompact b := hc
  let : EffectiveEpi p := by
    have : Flat p := inferInstanceAs (Flat (pullback.fst x b))
    have : Surjective p := inferInstanceAs (Surjective (pullback.fst x b))
    have : QuasiCompact p := inferInstanceAs (QuasiCompact (pullback.fst x b))
    infer_instance
  have : IsRegularEpi p := (isRegularEpi_iff_effectiveEpi p).2 inferInstance
  obtain ⟨g₀, h₀⟩ := IsRegularEpi.exists_of_isKernelPair p
    (IsKernelPair.of_hasPullback p) (g ≫ pullback.fst y b) hkernel
  refine ⟨g₀, ?_, h₀⟩
  apply (cancel_epi p).mp
  rw [← Category.assoc, h₀, Category.assoc, pullback.condition, ← Category.assoc, hg]
  exact (pullback.condition (f := x) (g := b)).symm

private theorem baseChange_eq {S T X Y : Scheme.{u}} (b : T ⟶ S)
    (x : X ⟶ S) (y : Y ⟶ S) (f₀ : X ⟶ Y) (hf₀ : f₀ ≫ y = x)
    (f : pullback x b ⟶ pullback y b)
    (hfst : pullback.fst x b ≫ f₀ = f ≫ pullback.fst y b)
    (hsnd : f ≫ pullback.snd y b = pullback.snd x b) :
    baseChangeMap b x y f₀ hf₀ = f := by
  apply pullback.hom_ext
  · exact (pullback.lift_fst _ _ _).trans hfst
  · exact (pullback.lift_snd _ _ _).trans hsnd.symm

private theorem lift_graph_closed {S X Y : Scheme.{u}} (w : Y ⟶ S) [IsSeparated w]
    (f : X ⟶ Y) (v : X ⟶ S) (hv : f ≫ w = v) :
    IsClosedImmersion (pullback.lift (𝟙 X) f ((Category.id_comp v).trans hv.symm)) := by
  subst v
  infer_instance

private theorem baseChange_comp {S T X Y Z : Scheme.{u}} (b : T ⟶ S)
    (x : X ⟶ S) (y : Y ⟶ S) (z : Z ⟶ S)
    (f : X ⟶ Y) (g : Y ⟶ Z) (hf : f ≫ y = x) (hg : g ≫ z = y)
    (hfg : (f ≫ g) ≫ z = x) :
    baseChangeMap b x z (f ≫ g) hfg = baseChangeMap b x y f hf ≫ baseChangeMap b y z g hg := by
  apply pullback.hom_ext
  · simp only [baseChangeMap, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
  · simp only [baseChangeMap, Category.assoc, pullback.lift_snd]

end OMA.S_mo_79998

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_79998

theorem OMA.solution : type_of% @OMA.S_mo_79998.main := by
  intro K L _ _ _ _ _ V W v w _ _ _ f hf V₀ W₀ Γ₀ _ hW₀ _ hfGal hφGal
  let b := fieldMap K L
  let fL := V₀.iso.hom ≫ f ≫ W₀.iso.inv
  let φL := Γ₀.iso.hom ≫ V₀.iso.inv
  have W_over : W₀.iso.inv ≫ pullback.snd W₀.map b = w := by
    rw [← W₀.iso_comp, Iso.inv_hom_id_assoc]
  have V_over : V₀.iso.inv ≫ pullback.snd V₀.map b = v := by
    rw [← V₀.iso_comp, Iso.inv_hom_id_assoc]
  have f_over : fL ≫ pullback.snd W₀.map b = pullback.snd V₀.map b := by
    simp only [fL, Category.assoc, W_over, hf, V₀.iso_comp]
    rfl
  have φ_over : φL ≫ pullback.snd V₀.map b = pullback.snd Γ₀.map b := by
    simp only [φL, Category.assoc, V_over, Γ₀.iso_comp]
    rfl
  obtain ⟨f₀, hf₀, hf₀proj⟩ := descends K L V₀.map W₀.map fL f_over hfGal
  obtain ⟨a, ha, haproj⟩ := descends K L Γ₀.map V₀.map φL φ_over hφGal
  have hf₀L := baseChange_eq b V₀.map W₀.map f₀ hf₀ fL hf₀proj f_over
  have haL := baseChange_eq b Γ₀.map V₀.map a ha φL haproj φ_over
  have hOuter : IsPullback (φL ≫ pullback.snd V₀.map b) (pullback.fst Γ₀.map b)
      b (a ≫ V₀.map) := by
    rw [φ_over, ha]
    exact (IsPullback.of_hasPullback Γ₀.map b).flip
  have hPullback := hOuter.of_right haproj.symm (IsPullback.of_hasPullback V₀.map b).flip
  obtain ⟨hbFlat, hbSurj, hbQC⟩ := fieldMap_properties K L
  let : Flat b := hbFlat
  let : Surjective b := hbSurj
  let : QuasiCompact b := hbQC
  have hφIso : IsIso φL := by
    dsimp [φL]
    infer_instance
  have : IsIso a := MorphismProperty.of_isPullback_of_descendsAlong
    (P := MorphismProperty.isomorphisms Scheme)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    hPullback ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hφIso
  let : IsSeparated W₀.map := hW₀.2.1
  let graph := pullback.lift (𝟙 V₀.scheme) f₀ ((Category.id_comp V₀.map).trans hf₀.symm)
  have : IsClosedImmersion graph := lift_graph_closed W₀.map f₀ V₀.map hf₀
  let j := a ≫ graph
  have jV : j ≫ pullback.fst V₀.map W₀.map = a := by
    simp only [j, graph, Category.assoc, pullback.lift_fst, Category.comp_id]
  have jW : j ≫ pullback.snd V₀.map W₀.map = a ≫ f₀ := by
    simp only [j, graph, Category.assoc, pullback.lift_snd]
  have hcomp : (a ≫ f₀) ≫ W₀.map = Γ₀.map := by rw [Category.assoc, hf₀, ha]
  refine ⟨j, f₀, hf₀, jV.symm ▸ ha, jW.symm ▸ hcomp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact inferInstanceAs (IsClosedImmersion (a ≫ graph))
  · rwa [jV]
  · rw [jV, jW]
  · simp only [jV]
    change baseChangeMap b Γ₀.map V₀.map a ha ≫ V₀.iso.hom = _
    simp only [haL, φL, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · change baseChangeMap b V₀.map W₀.map f₀ hf₀ ≫ W₀.iso.hom = _
    simp only [hf₀L, fL, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · simp only [jW]
    change baseChangeMap b Γ₀.map W₀.map (a ≫ f₀) hcomp ≫ W₀.iso.hom = _
    rw [baseChange_comp b Γ₀.map V₀.map W₀.map a f₀ ha hf₀ hcomp, haL, hf₀L]
    simp only [φL, fL, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      Category.comp_id]
