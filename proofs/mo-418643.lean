import OMAStatements.S_mo_418643

/-!
Crux. For every finite category J with finite hom sets, every abelian category C,
every diagram F : J ⥤ C, and every n : ℕ, let U restrict a diagram to the
discrete category on the objects of J, let R be its coinduction right adjoint,
and let Q be the cokernel of the unit η : 𝟭 (J ⥤ C) ⟶ U ⋙ R.
Then η at Q iterated n times on (U ⋙ R).obj F has a retraction in J ⥤ C.
Consequently the limit of the canonical coinduced resolution of (U ⋙ R).obj F
is exact in all positive degrees.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive CategoryTheory.Functor
open OMA.S_mo_418643

noncomputable section

universe u v w s

namespace Mo418643

section Coinduction

variable (J : Type u) [Category J] [Finite J]
variable (C : Type v) [Category.{w} C] [Abelian C]

private abbrev forgetArrows : (J ⥤ C) ⥤ (Discrete J ⥤ C) :=
  (whiskeringLeft (Discrete J) J C).obj (Discrete.functor id)

variable [∀ x y : J, Finite (x ⟶ y)]

private abbrev ArrowsFrom (x : J) := Σ y : J, x ⟶ y

private abbrev coinduce : (Discrete J ⥤ C) ⥤ (J ⥤ C) where
  obj F :=
    { obj := fun x => ∏ᶜ fun a : ArrowsFrom J x => F.obj ⟨a.1⟩
      map := fun {x y} f => Pi.lift fun a : ArrowsFrom J y =>
        Pi.π (fun b : ArrowsFrom J x => F.obj ⟨b.1⟩) ⟨a.1, f ≫ a.2⟩
      map_id := fun x => by
        apply Pi.hom_ext
        rintro ⟨a, h⟩
        simp only [Pi.lift_π, Category.id_comp]
        let p (k : x ⟶ a) : (∏ᶜ fun b : ArrowsFrom J x => F.obj ⟨b.1⟩) ⟶ F.obj ⟨a⟩ :=
          Pi.π (fun b : ArrowsFrom J x => F.obj ⟨b.1⟩) ⟨a, k⟩
        exact congrArg p (Category.id_comp h)
      map_comp := fun {x y z} f g => by
        apply Pi.hom_ext
        rintro ⟨a, h⟩
        simp only [Pi.lift_π, Category.assoc]
        let p (k : x ⟶ a) : (∏ᶜ fun b : ArrowsFrom J x => F.obj ⟨b.1⟩) ⟶ F.obj ⟨a⟩ :=
          Pi.π (fun b : ArrowsFrom J x => F.obj ⟨b.1⟩) ⟨a, k⟩
        exact congrArg p (Category.assoc f g h) }
  map α :=
    { app := fun x => Pi.lift fun a : ArrowsFrom J x => Pi.π _ a ≫ α.app ⟨a.1⟩
      naturality := fun x y f => by
        apply Pi.hom_ext
        intro a
        simp }
  map_id F := by
    apply NatTrans.ext
    funext x
    apply Pi.hom_ext
    intro a
    simp
  map_comp α β := by
    apply NatTrans.ext
    funext x
    apply Pi.hom_ext
    intro a
    simp [Category.assoc]

private def coinduceAdj : forgetArrows J C ⊣ coinduce J C :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun F G =>
        { toFun := fun f =>
            { app := fun x => Pi.lift fun a : ArrowsFrom J x => F.map a.2 ≫ f.app ⟨a.1⟩
              naturality := fun x y g => by
                apply Pi.hom_ext
                intro a
                simp only [coinduce, Pi.lift_π, Category.assoc]
                rw [← Category.assoc, ← F.map_comp] }
          invFun := fun f =>
            { app := fun x => f.app x.as ≫ Pi.π (fun a : ArrowsFrom J x.as => G.obj ⟨a.1⟩)
                ⟨x.as, 𝟙 x.as⟩
              naturality := by
                intro x y f
                have e : x = y := Discrete.ext (Discrete.eq_of_hom f)
                subst y
                have hf : f = 𝟙 _ := Subsingleton.elim _ _
                subst f
                simp }
          left_inv := fun f => by
            apply NatTrans.ext
            funext x
            simp [coinduce, forgetArrows]
          right_inv := fun f => by
            apply NatTrans.ext
            funext x
            apply Pi.hom_ext
            rintro ⟨a, h⟩
            simp only [Pi.lift_π]
            rw [← Category.assoc, f.naturality, Category.assoc]
            simp only [coinduce, Pi.lift_π]
            let p (k : x ⟶ a) : F.obj x ⟶ G.obj ⟨a⟩ :=
              f.app x ≫ Pi.π (fun b : ArrowsFrom J x => G.obj ⟨b.1⟩) ⟨a, k⟩
            exact congrArg p (Category.comp_id h) }
      homEquiv_naturality_left_symm := by
        intros
        apply NatTrans.ext
        funext x
        simp [forgetArrows]
      homEquiv_naturality_right := by
        intros
        apply NatTrans.ext
        funext x
        apply Pi.hom_ext
        intro a
        dsimp
        simp [Category.assoc] }

private instance : (coinduce J C).IsRightAdjoint :=
  ⟨_, ⟨coinduceAdj J C⟩⟩

private instance : (coinduce J C).Additive :=
  (coinduce J C).additive_of_preserves_binary_products

private abbrev filler := forgetArrows J C ⋙ coinduce J C

private abbrev unit : 𝟭 (J ⥤ C) ⟶ filler J C := (coinduceAdj J C).unit

private lemma unit_mono (F : J ⥤ C) : Mono ((unit J C).app F) := by
  apply (NatTrans.mono_iff_mono_app _).2
  intro x
  let r := ((coinduceAdj J C).counit.app ((forgetArrows J C).obj F)).app ⟨x⟩
  have h : ((unit J C).app F).app x ≫ r = 𝟙 (F.obj x) :=
    NatTrans.congr_app ((coinduceAdj J C).left_triangle_components F) ⟨x⟩
  exact ⟨fun g₁ g₂ e => by simpa [Category.assoc, h] using e =≫ r⟩

private lemma unit_split_on_filler (F : J ⥤ C) :
    IsSplitMono ((unit J C).app ((filler J C).obj F)) :=
  ⟨⟨⟨(coinduce J C).map ((coinduceAdj J C).counit.app ((forgetArrows J C).obj F)),
    (coinduceAdj J C).right_triangle_components ((forgetArrows J C).obj F)⟩⟩⟩

private instance : PreservesFiniteLimits (forgetArrows J C) :=
  preservesFiniteLimits_of_evaluation _ fun _ => by
    change PreservesFiniteLimits ((evaluation J C).obj _)
    infer_instance

private instance : PreservesFiniteColimits (forgetArrows J C) :=
  preservesFiniteColimits_of_evaluation _ fun _ => by
    change PreservesFiniteColimits ((evaluation J C).obj _)
    infer_instance

private instance : (forgetArrows J C).Additive :=
  (forgetArrows J C).additive_of_preserves_binary_products

private abbrev evalArrows (x : J) : (Discrete J ⥤ C) ⥤ (Discrete (ArrowsFrom J x) ⥤ C) :=
  (whiskeringLeft _ _ C).obj (Discrete.functor fun a : ArrowsFrom J x => ⟨a.1⟩)

private instance (x : J) : PreservesFiniteColimits (evalArrows J C x) :=
  preservesFiniteColimits_of_evaluation _ fun _ => by
    change PreservesFiniteColimits ((evaluation (Discrete J) C).obj _)
    infer_instance

private def coinduceEvalIso (x : J) :
    coinduce J C ⋙ (evaluation J C).obj x ≅ evalArrows J C x ⋙ lim :=
  NatIso.ofComponents (fun F => Pi.isoLimit ((evalArrows J C x).obj F)) (by
    intro F G f
    apply limit.hom_ext
    rintro ⟨a⟩
    simp [Category.assoc])

private lemma discreteLim_exact (K : Type*) [Finite K] :
    PreservesFiniteColimits (lim : (Discrete K ⥤ C) ⥤ C) :=
  letI : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  preservesFiniteColimits_of_natIso HasBiproductsOfShape.colimIsoLim

private instance : PreservesFiniteColimits (coinduce J C) :=
  preservesFiniteColimits_of_evaluation _ fun x => by
    letI := discreteLim_exact C (ArrowsFrom J x)
    exact preservesFiniteColimits_of_natIso (coinduceEvalIso J C x).symm

variable [FinCategory J]

private abbrev diagramLimit : (J ⥤ C) ⥤ C := lim

private def coinduceLimitIso : coinduce J C ⋙ diagramLimit J C ≅ (lim : (Discrete J ⥤ C) ⥤ C) := by
  let h : (const J : C ⥤ J ⥤ C) ⋙ forgetArrows J C ≅ const (Discrete J) :=
    NatIso.ofComponents (fun X => NatIso.ofComponents (fun _ => Iso.refl X) (by simp)) (by
      intros
      ext
      simp)
  exact Adjunction.rightAdjointUniq
    ((constLimAdj.comp (coinduceAdj J C)).ofNatIsoLeft h) constLimAdj

private instance : PreservesFiniteColimits (coinduce J C ⋙ diagramLimit J C) :=
  letI := discreteLim_exact C J
  preservesFiniteColimits_of_natIso (coinduceLimitIso J C).symm

private lemma fillerLimit_exact (S : ShortComplex (J ⥤ C)) (hS : S.ShortExact) :
    (S.map (filler J C ⋙ diagramLimit J C)).ShortExact :=
  (hS.map_of_exact (forgetArrows J C)).map_of_exact (coinduce J C ⋙ diagramLimit J C)

end Coinduction

section Quotient

variable {A : Type*} [Category* A] [Abelian A]

private abbrev monoSequence {X Y : A} (i : X ⟶ Y) : ShortComplex A :=
  ShortComplex.mk i (cokernel.π i) (cokernel.condition i)

private lemma monoSequence_exact {X Y : A} (i : X ⟶ Y) [Mono i] :
    (monoSequence i).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel i) inferInstance inferInstance

private abbrev quotient {R : A ⥤ A} (η : 𝟭 A ⟶ R) : A ⥤ A where
  obj X := cokernel (η.app X)
  map f := cokernel.map _ _ f (R.map f) (η.naturality f).symm
  map_id X := by
    apply (cancel_epi (cokernel.π (η.app X))).1
    simp
  map_comp f g := by
    apply (cancel_epi (cokernel.π _)).1
    simp [Category.assoc]

private instance {R : A ⥤ A} [R.Additive] (η : 𝟭 A ⟶ R) : (quotient η).Additive where
  map_add := by
    intros X Y f g
    apply (cancel_epi (cokernel.π (η.app X))).1
    rw [Preadditive.comp_add]
    simp [quotient, Functor.map_add, add_comp]

private def projection {R : A ⥤ A} (η : 𝟭 A ⟶ R) : R ⟶ quotient η where
  app X := cokernel.π (η.app X)
  naturality X Y f := by simp [quotient]

private abbrev iterate (Q : A ⥤ A) : ℕ → A ⥤ A
  | 0 => 𝟭 A
  | n + 1 => iterate Q n ⋙ Q

private instance (Q : A ⥤ A) [Q.Additive] (n : ℕ) : (iterate Q n).Additive := by
  induction n with
  | zero => exact (inferInstance : (𝟭 A).Additive)
  | succ n ih =>
    change (iterate Q n ⋙ Q).Additive
    infer_instance

/-- A split augmentation presents its cokernel as a retract of a coinduced
object. The next augmentation splits by naturality along this retraction. -/
private lemma splitIterates {R : A ⥤ A} (η : 𝟭 A ⟶ R)
    (hη : ∀ X, Mono (η.app X))
    (hR : ∀ X, IsSplitMono (η.app (R.obj X))) (X : A) (n : ℕ) :
    IsSplitMono (η.app ((iterate (quotient η) n).obj (R.obj X))) := by
  induction n with
  | zero => exact hR X
  | succ n ih =>
    let Y := (iterate (quotient η) n).obj (R.obj X)
    let _ : Mono (η.app Y) := hη Y
    let S := monoSequence (η.app Y)
    let e := monoSequence_exact (η.app Y)
    let t := ShortComplex.Splitting.ofExactOfRetraction S e.exact
      (retraction (η.app Y)) (IsSplitMono.id (η.app Y)) e.epi_g
    let _ := hR Y
    let s : (quotient η).obj Y ⟶ R.obj Y := t.s
    let r : R.obj (R.obj Y) ⟶ R.obj Y := retraction (η.app (R.obj Y))
    change IsSplitMono (η.app ((quotient η).obj Y))
    refine ⟨⟨⟨R.map s ≫ r ≫ (projection η).app Y, ?_⟩⟩⟩
    rw [← Category.assoc, ← η.naturality s]
    rw [Category.assoc, ← Category.assoc (η.app (R.obj Y)) r, IsSplitMono.id, Category.id_comp]
    exact t.s_g

private def quotientSnake {R : A ⥤ A} [R.Additive] (η : 𝟭 A ⟶ R)
    {S : ShortComplex A} (hS : S.ShortExact) (hRS : (S.map R).ShortExact) :
    ShortComplex.SnakeInput A where
  L₀ := kernel (S.mapNatTrans η)
  L₁ := S
  L₂ := S.map R
  L₃ := S.map (quotient η)
  v₀₁ := kernel.ι (S.mapNatTrans η)
  v₁₂ := S.mapNatTrans η
  v₂₃ := S.mapNatTrans (projection η)
  w₀₂ := kernel.condition _
  w₁₃ := by ext <;> exact cokernel.condition _
  h₀ := kernelIsKernel _
  h₃ := by
    apply ShortComplex.isColimitOfIsColimitπ <;>
      apply (CokernelCofork.isColimitMapCoconeEquiv _ _).2 <;>
      exact cokernelIsCokernel _
  L₁_exact := hS.exact
  epi_L₁_g := hS.epi_g
  L₂_exact := hRS.exact
  mono_L₂_f := hRS.mono_f

private lemma quotient_shortExact {R : A ⥤ A} [R.Additive] (η : 𝟭 A ⟶ R)
    (hη : ∀ X, Mono (η.app X)) {S : ShortComplex A} (hS : S.ShortExact)
    (hRS : (S.map R).ShortExact) : (S.map (quotient η)).ShortExact := by
  let d := quotientSnake η hS hRS
  letI : Mono (S.mapNatTrans η) := by
    constructor
    intro Z f g h
    have m₁ := hη S.X₁
    have m₂ := hη S.X₂
    have m₃ := hη S.X₃
    apply ShortComplex.hom_ext
    · exact (cancel_mono (η.app S.X₁)).1 (congrArg ShortComplex.Hom.τ₁ h)
    · exact (cancel_mono (η.app S.X₂)).1 (congrArg ShortComplex.Hom.τ₂ h)
    · exact (cancel_mono (η.app S.X₃)).1 (congrArg ShortComplex.Hom.τ₃ h)
  have hz : IsZero d.L₀.X₃ :=
    ShortComplex.π₃.map_isZero (isZero_kernel_of_mono (S.mapNatTrans η))
  letI : Epi d.L₂.g := hRS.epi_g
  exact ShortComplex.ShortExact.mk' d.L₃_exact
    ((d.L₂'.exact_iff_mono (hz.eq_zero_of_src d.δ)).1 d.L₂'_exact)
    (inferInstanceAs (Epi d.L₃.g))

private lemma iterate_shortExact (Q : A ⥤ A) [Q.Additive]
    (hQ : ∀ S : ShortComplex A, S.ShortExact → (S.map Q).ShortExact)
    {S : ShortComplex A} (hS : S.ShortExact) (n : ℕ) :
    (S.map (iterate Q n)).ShortExact := by
  induction n with
  | zero => exact hS
  | succ n ih => exact hQ _ ih

end Quotient

section Resolution

open HomologicalComplex


variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
variable {R : A ⥤ A} [R.Additive] (η : 𝟭 A ⟶ R) (L : A ⥤ B) [L.Additive]

private abbrev stage (X : A) (n : ℕ) := (iterate (quotient η) n).obj X

private abbrev step (X : A) (n : ℕ) :
    R.obj (stage η X n) ⟶ R.obj (stage η X (n + 1)) :=
  (projection η).app (stage η X n) ≫ η.app (stage η X (n + 1))

private lemma step_sq (X : A) (n : ℕ) :
    L.map (step η X n) ≫ L.map (step η X (n + 1)) = 0 := by
  rw [← L.map_comp]
  have h : step η X n ≫ step η X (n + 1) = 0 := by
    change (_ ≫ η.app (stage η X (n + 1))) ≫
      (cokernel.π (η.app (stage η X (n + 1))) ≫ _) = 0
    simp
  rw [h, L.map_zero]

private abbrev complex (X : A) : CochainComplex B ℕ :=
  CochainComplex.of (fun n => L.obj (R.obj (stage η X n)))
    (fun n => L.map (step η X n)) (step_sq η L X)

private lemma complex_d (X : A) (n : ℕ) :
    (complex η L X).d n (n + 1) = L.map (step η X n) :=
  CochainComplex.of_d (fun k => L.obj (R.obj (stage η X k)))
    (fun k => L.map (step η X k)) n

private abbrev term (n : ℕ) := iterate (quotient η) n ⋙ R ⋙ L

private lemma term_comm {X Y : A} (f : X ⟶ Y) (n : ℕ) :
    (term η L n).map f ≫ (complex η L Y).d n (n + 1) =
      (complex η L X).d n (n + 1) ≫ (term η L (n + 1)).map f := by
  rw [complex_d, complex_d]
  let a := (iterate (quotient η) n).map f
  change L.map (R.map a) ≫ L.map (step η Y n) =
    L.map (step η X n) ≫ L.map (R.map ((quotient η).map a))
  simp only [← L.map_comp]
  congr 1
  change R.map a ≫ ((projection η).app (stage η Y n) ≫ η.app (stage η Y (n + 1))) =
    ((projection η).app (stage η X n) ≫ η.app (stage η X (n + 1))) ≫
      R.map ((quotient η).map a)
  rw [← Category.assoc, (projection η).naturality a, Category.assoc, Category.assoc]
  exact congrArg (fun k => (projection η).app (stage η X n) ≫ k)
    (η.naturality ((quotient η).map a))

private abbrev resolution : A ⥤ CochainComplex B ℕ where
  obj := complex η L
  map f := CochainComplex.ofHom (fun n => (term η L n).map f) (term_comm η L f)
  map_id X := by
    ext n
    exact (term η L n).map_id X
  map_comp f g := by
    ext n
    exact (term η L n).map_comp f g

private instance : (resolution η L).Additive where
  map_add := by
    intro X Y f g
    ext n
    exact (term η L n).map_add

private lemma resolution_shortExact
    (hterm : ∀ (n : ℕ) (S : ShortComplex A), S.ShortExact → (S.map (term η L n)).ShortExact)
    {S : ShortComplex A} (hS : S.ShortExact) : (S.map (resolution η L)).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ (fun n => hterm n S hS)

private abbrev cohomology (n : ℕ) := resolution η L ⋙ homologyFunctor B (ComplexShape.up ℕ) n

private lemma augment_zero (X : A) :
    L.map (η.app X) ≫ (complex η L X).d 0 1 = 0 := by
  rw [complex_d η L X 0, ← L.map_comp]
  have h : η.app X ≫ step η X 0 = 0 := by
    change η.app X ≫ cokernel.π (η.app X) ≫ _ = 0
    simp
  rw [h, L.map_zero]

private abbrev augmentCycles (X : A) :=
  (complex η L X).liftCycles (i := 0) (L.map (η.app X)) 1 (by simp) (augment_zero η L X)

private lemma augmentCycles_iso [PreservesFiniteLimits L] (hm : ∀ X, Mono (η.app X)) (X : A) :
    IsIso (augmentCycles η L X) := by
  let Y := (quotient η).obj X
  letI : Mono (η.app X) := hm X
  letI : Mono (η.app Y) := hm Y
  let S := monoSequence (η.app X)
  have hK : IsLimit ((KernelFork.ofι S.f S.zero).map L) :=
    KernelFork.mapIsLimit _ (monoSequence_exact (η.app X)).exact.fIsKernel L
  apply (CochainComplex.isIso_liftCycles_iff _ _ _).2
  apply (ShortComplex.exact_and_mono_f_iff_f_is_kernel _).2
  have hd : (complex η L X).d 0 1 = L.map S.g ≫ L.map (η.app Y) :=
    (complex_d η L X 0).trans (L.map_comp _ _)
  exact ⟨isKernelCompMono hK (L.map (η.app Y)) hd⟩

private def degreeZeroIso [PreservesFiniteLimits L] (hm : ∀ X, Mono (η.app X)) :
    L ≅ cohomology η L 0 :=
  NatIso.ofComponents (fun X =>
    letI := augmentCycles_iso η L hm X
    asIso (augmentCycles η L X) ≪≫ (complex η L X).isoHomologyπ₀) (by
      intro X Y f
      change L.map f ≫ augmentCycles η L Y ≫ (complex η L Y).homologyπ 0 =
        (augmentCycles η L X ≫ (complex η L X).homologyπ 0) ≫
          homologyMap ((resolution η L).map f) 0
      rw [Category.assoc, homologyπ_naturality, ← Category.assoc, ← Category.assoc]
      congr 1
      apply (cancel_mono ((complex η L Y).iCycles 0)).1
      let m : complex η L X ⟶ complex η L Y := (resolution η L).map f
      change (L.map f ≫ augmentCycles η L Y) ≫ _ =
        (augmentCycles η L X ≫ cyclesMap m 0) ≫ _
      simp only [Category.assoc, liftCycles_i, cyclesMap_i m 0, liftCycles_i_assoc]
      change L.map f ≫ L.map (η.app Y) = L.map (η.app X) ≫ L.map (R.map f)
      simp only [← L.map_comp]
      exact congrArg L.map (η.naturality f))

private lemma splitStage (hm : ∀ X, Mono (η.app X))
    (hs : ∀ X, IsSplitMono (η.app (R.obj X))) (X : A) (n : ℕ) :
    ((monoSequence (η.app (stage η (R.obj X) n))).map L).ShortExact := by
  let Y := stage η (R.obj X) n
  letI := splitIterates η hm hs X n
  let h := monoSequence_exact (η.app Y)
  exact ((ShortComplex.Splitting.ofExactOfRetraction _ h.exact
    (retraction (η.app Y)) (IsSplitMono.id (η.app Y)) h.epi_g).map L).shortExact

/-- At each positive degree, compare the two differentials with the split
short exact sequence at that stage. The adjacent quotient is epic and the
adjacent unit is monic. -/
private lemma vanishes (hm : ∀ X, Mono (η.app X))
    (hs : ∀ X, IsSplitMono (η.app (R.obj X))) (X : A) (n : ℕ) :
    IsZero ((cohomology η L (n + 1)).obj (R.obj X)) := by
  let K := complex η L (R.obj X)
  let S := K.sc' n (n + 1) (n + 2)
  let Y := stage η (R.obj X) (n + 1)
  let p := L.map ((projection η).app (stage η (R.obj X) n))
  let e := L.map (η.app Y)
  let q := L.map ((projection η).app Y)
  let i := L.map (η.app (stage η (R.obj X) (n + 2)))
  have hf : S.f = p ≫ e := by
    change K.d n (n + 1) = _
    exact (complex_d η L _ _).trans (L.map_comp _ _)
  have hg : S.g = q ≫ i := by
    change K.d (n + 1) (n + 2) = _
    exact (complex_d η L _ _).trans (L.map_comp _ _)
  let T := (monoSequence (η.app Y)).map L
  let U := ShortComplex.mk e (q ≫ i) (by
    rw [← Category.assoc]
    exact (T.zero =≫ i).trans zero_comp)
  let a : S ⟶ U := ShortComplex.homMk p (𝟙 _) (𝟙 _)
    (hf.symm.trans (Category.comp_id S.f).symm)
    ((Category.id_comp (q ≫ i)).trans (hg.symm.trans (Category.comp_id S.g).symm))
  let b : T ⟶ U := ShortComplex.homMk (𝟙 _) (𝟙 _) i
    ((Category.id_comp e).trans (Category.comp_id e).symm) (Category.id_comp (q ≫ i))
  letI : Epi p := (splitStage η L hm hs X n).epi_g
  letI : Mono i := (splitStage η L hm hs X (n + 2)).mono_f
  letI : Epi a.τ₁ := ‹Epi p›
  letI : IsIso a.τ₂ := inferInstanceAs (IsIso (𝟙 S.X₂))
  letI : Mono a.τ₃ := inferInstanceAs (Mono (𝟙 S.X₃))
  letI : Epi b.τ₁ := inferInstanceAs (Epi (𝟙 T.X₁))
  letI : IsIso b.τ₂ := inferInstanceAs (IsIso (𝟙 T.X₂))
  letI : Mono b.τ₃ := ‹Mono i›
  have ha : S.Exact ↔ U.Exact := ShortComplex.exact_iff_of_epi_of_isIso_of_mono a
  have hb : T.Exact ↔ U.Exact := ShortComplex.exact_iff_of_epi_of_isIso_of_mono b
  exact ((K.exactAt_iff' n (n + 1) (n + 2) (by simp) (by simp)).2
    (ha.2 (hb.1 (splitStage η L hm hs X (n + 1)).exact))).isZero_homology

private lemma homologyδ_naturality {S T : ShortComplex (CochainComplex B ℕ)}
    (m : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact) (n : ℕ) :
    homologyMap m.τ₃ n ≫ hT.δ n (n + 1) rfl =
      hS.δ n (n + 1) rfl ≫ homologyMap m.τ₁ (n + 1) := by
  let c := ComplexShape.up ℕ
  let a := HomologySequence.snakeInput hS n (n + 1) rfl
  let b := HomologySequence.snakeInput hT n (n + 1) rfl
  let f : a ⟶ b :=
    { f₀ := (homologyFunctor B c n).mapShortComplex.map m
      f₁ := (opcyclesFunctor B c n).mapShortComplex.map m
      f₂ := (cyclesFunctor B c (n + 1)).mapShortComplex.map m
      f₃ := (homologyFunctor B c (n + 1)).mapShortComplex.map m
      comm₀₁ := by ext <;> apply (natTransHomologyι B c n).naturality
      comm₁₂ := by ext <;> apply (natTransOpCyclesToCycles B c n (n + 1)).naturality
      comm₂₃ := by ext <;> apply (natTransHomologyπ B c (n + 1)).naturality }
  exact (ShortComplex.SnakeInput.naturality_δ f).symm

private def delta [PreservesFiniteLimits L] (hm : ∀ X, Mono (η.app X))
    (hterm : ∀ (n : ℕ) (S : ShortComplex A), S.ShortExact → (S.map (term η L n)).ShortExact) :
    CohomologicalDeltaFunctor A B where
  T := cohomology η L
  additive _ := inferInstance
  δ n _ hS := (resolution_shortExact η L hterm hS).δ n (n + 1) rfl
  naturality n {_ _} m hS hT :=
    homologyδ_naturality ((resolution η L).mapShortComplex.map m)
      (resolution_shortExact η L hterm hS) (resolution_shortExact η L hterm hT) n
  mono_zero S hS := by
    let e := degreeZeroIso η L hm
    letI := hS.mono_f
    have h : Mono (L.map S.f ≫ e.hom.app S.X₂) := inferInstance
    rw [e.hom.naturality] at h
    have h' : Mono (e.inv.app S.X₁ ≫ (e.hom.app S.X₁ ≫ (cohomology η L 0).map S.f)) :=
      mono_comp _ _
    rwa [← Category.assoc, e.inv_hom_id_app, Category.id_comp] at h'
  exact_middle n _ hS := ⟨_, (resolution_shortExact η L hterm hS).homology_exact₂ n⟩
  exact_before_δ n _ hS := ⟨_, (resolution_shortExact η L hterm hS).homology_exact₃ n (n + 1) rfl⟩
  exact_after_δ n _ hS := ⟨_, (resolution_shortExact η L hterm hS).homology_exact₁ n (n + 1) rfl⟩

end Resolution

section Universality


variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]

private lemma connecting_epi (D : CohomologicalDeltaFunctor A B) (n : ℕ)
    (S : ShortComplex A) (hS : S.ShortExact)
    (hz : IsZero ((D.T (n + 1)).obj S.X₂)) : Epi (D.δ n S hS) := by
  obtain ⟨w, hw⟩ := D.exact_after_δ n S hS
  exact (ShortComplex.exact_iff_epi _ (hz.eq_zero_of_tgt _)).1 hw

private def extendAt (D E : CohomologicalDeltaFunctor A B) (n : ℕ)
    (φ : D.T n ⟶ E.T n) (S : ShortComplex A) (hS : S.ShortExact)
    [Epi (D.δ n S hS)] : (D.T (n + 1)).obj S.X₁ ⟶ (E.T (n + 1)).obj S.X₁ := by
  exact (D.exact_before_δ n S hS).choose_spec.desc (φ.app S.X₃ ≫ E.δ n S hS) (by
    rw [← Category.assoc, φ.naturality S.g, Category.assoc,
      (E.exact_before_δ n S hS).choose, comp_zero])

private lemma extendAt_eq (D E : CohomologicalDeltaFunctor A B) (n : ℕ)
    (φ : D.T n ⟶ E.T n) (S : ShortComplex A) (hS : S.ShortExact)
    [Epi (D.δ n S hS)] :
    D.δ n S hS ≫ extendAt D E n φ S hS = φ.app S.X₃ ≫ E.δ n S hS := by
  exact (D.exact_before_δ n S hS).choose_spec.g_desc _ _

private def monoSequenceMap {X Y X' Y' : A} {i : X ⟶ Y} {i' : X' ⟶ Y'}
    (a : X ⟶ X') (b : Y ⟶ Y') (h : i ≫ b = a ≫ i') :
    monoSequence i ⟶ monoSequence i' :=
  ShortComplex.homMk a b (cokernel.map _ _ a b h) h.symm (by simp)

variable {R : A ⥤ A} (η : 𝟭 A ⟶ R) (hm : ∀ X, Mono (η.app X))

private abbrev effacement (X : A) := monoSequence (η.app X)

include hm in
private lemma effacement_exact (X : A) : (effacement η X).ShortExact :=
  letI := hm X
  monoSequence_exact (η.app X)

variable (D E : CohomologicalDeltaFunctor A B)
variable (hz : ∀ (n : ℕ) (X : A), IsZero ((D.T (n + 1)).obj (R.obj X)))

private def extend (n : ℕ) (φ : D.T n ⟶ E.T n) : D.T (n + 1) ⟶ E.T (n + 1) where
  app X :=
    letI := connecting_epi D n (effacement η X) (effacement_exact η hm X) (hz n X)
    extendAt D E n φ (effacement η X) (effacement_exact η hm X)
  naturality X Y f := by
    let S := effacement η X
    let T := effacement η Y
    let hS := effacement_exact η hm X
    let hT := effacement_exact η hm Y
    letI := connecting_epi D n S hS (hz n X)
    letI := connecting_epi D n T hT (hz n Y)
    let m := monoSequenceMap f (R.map f) (η.naturality f).symm
    change (D.T (n + 1)).map m.τ₁ ≫ extendAt D E n φ T hT =
      extendAt D E n φ S hS ≫ (E.T (n + 1)).map m.τ₁
    apply (cancel_epi (D.δ n S hS)).1
    rw [← Category.assoc, ← D.naturality n m hS hT, Category.assoc, extendAt_eq,
      ← Category.assoc, φ.naturality m.τ₃, Category.assoc, E.naturality n m hS hT,
      ← Category.assoc, ← extendAt_eq, Category.assoc]

/-- Push the two short exact sequences into the sequence for the composite
monomorphism. Both comparisons induce the identity at the left endpoint. -/
private lemma extend_compatible (n : ℕ) (φ : D.T n ⟶ E.T n)
    (S : ShortComplex A) (hS : S.ShortExact) :
    φ.app S.X₃ ≫ E.δ n S hS = D.δ n S hS ≫ (extend η hm D E hz n φ).app S.X₁ := by
  let X := S.X₁
  let Y := S.X₂
  let i := S.f ≫ η.app Y
  letI := hS.mono_f
  letI := hS.epi_g
  letI := hm Y
  letI : Mono i := inferInstanceAs (Mono (S.f ≫ η.app Y))
  let T := monoSequence i
  let hT := monoSequence_exact i
  letI := connecting_epi D n T hT (hz n Y)
  let U := effacement η X
  let hU := effacement_exact η hm X
  letI := connecting_epi D n U hU (hz n X)
  let f : S ⟶ T := ShortComplex.homMk (𝟙 X) (η.app Y)
    (hS.exact.desc (η.app Y ≫ cokernel.π i) (by rw [← Category.assoc]; exact cokernel.condition i))
    (by dsimp [T, i]; exact Category.id_comp _) (hS.exact.g_desc _ _).symm
  let g : U ⟶ T := monoSequenceMap (𝟙 X) (R.map S.f) (by
    simpa [i, Y] using (η.naturality S.f).symm)
  have hg : extendAt D E n φ T hT = extendAt D E n φ U hU := by
    apply (cancel_epi (D.δ n U hU)).1
    rw [extendAt_eq]
    have hD := D.naturality n g hU hT
    have hE := E.naturality n g hU hT
    change (D.T n).map g.τ₃ ≫ D.δ n T hT = D.δ n U hU ≫ (D.T (n + 1)).map (𝟙 X) at hD
    change (E.T n).map g.τ₃ ≫ E.δ n T hT = E.δ n U hU ≫ (E.T (n + 1)).map (𝟙 X) at hE
    have hd : (D.T n).map g.τ₃ ≫ D.δ n T hT = D.δ n U hU := by
      exact hD.trans ((congrArg (fun k => D.δ n U hU ≫ k)
        ((D.T (n + 1)).map_id X)).trans (Category.comp_id _))
    have he : (E.T n).map g.τ₃ ≫ E.δ n T hT = E.δ n U hU := by
      exact hE.trans ((congrArg (fun k => E.δ n U hU ≫ k)
        ((E.T (n + 1)).map_id X)).trans (Category.comp_id _))
    rw [← hd, Category.assoc, extendAt_eq, ← Category.assoc, φ.naturality, Category.assoc, he]
  have hD := D.naturality n f hS hT
  have hE := E.naturality n f hS hT
  change (D.T n).map f.τ₃ ≫ D.δ n T hT = D.δ n S hS ≫ (D.T (n + 1)).map (𝟙 X) at hD
  change (E.T n).map f.τ₃ ≫ E.δ n T hT = E.δ n S hS ≫ (E.T (n + 1)).map (𝟙 X) at hE
  have hd : (D.T n).map f.τ₃ ≫ D.δ n T hT = D.δ n S hS := by
    exact hD.trans ((congrArg (fun k => D.δ n S hS ≫ k)
      ((D.T (n + 1)).map_id X)).trans (Category.comp_id _))
  have he : (E.T n).map f.τ₃ ≫ E.δ n T hT = E.δ n S hS := by
    exact hE.trans ((congrArg (fun k => E.δ n S hS ≫ k)
      ((E.T (n + 1)).map_id X)).trans (Category.comp_id _))
  change _ = D.δ n S hS ≫ extendAt D E n φ U hU
  rw [← hg, ← hd, Category.assoc, extendAt_eq, ← Category.assoc, φ.naturality,
    Category.assoc, he]

include η hm hz in
private lemma universalOfEffacement : D.IsUniversal := by
  intro E φ
  let τ : ∀ n, D.T n ⟶ E.T n :=
    Nat.rec (motive := fun n => D.T n ⟶ E.T n) φ (extend η hm D E hz)
  refine ⟨τ, ⟨rfl, fun n S hS => extend_compatible η hm D E hz n (τ n) S hS⟩, ?_⟩
  intro σ hσ
  funext n
  induction n with
  | zero => exact hσ.1
  | succ n ih =>
    apply NatTrans.ext
    funext X
    let S := effacement η X
    let hS := effacement_exact η hm X
    letI := connecting_epi D n S hS (hz n X)
    apply (cancel_epi (D.δ n S hS)).1
    change D.δ n S hS ≫ (σ (n + 1)).app S.X₁ =
      D.δ n S hS ≫ (extend η hm D E hz n (τ n)).app S.X₁
    rw [← hσ.2 n S hS, ih, extend_compatible η hm D E hz n (τ n) S hS]

end Universality

end Mo418643

theorem OMA.solution : type_of% @OMA.S_mo_418643.main := by
  intro I _ _ C _ _ _
  letI := Fintype.ofFinite I
  letI : ∀ x y : Iᵒᵖ, Finite (x ⟶ y) := fun x y => inferInstance
  let R := Mo418643.filler Iᵒᵖ C
  let η : 𝟭 (Iᵒᵖ ⥤ C) ⟶ R := Mo418643.unit Iᵒᵖ C
  let L : (Iᵒᵖ ⥤ C) ⥤ C := Mo418643.diagramLimit Iᵒᵖ C
  letI : R.Additive := inferInstanceAs ((Mo418643.filler Iᵒᵖ C).Additive)
  letI : PreservesFiniteLimits L :=
    inferInstanceAs (PreservesFiniteLimits (Mo418643.diagramLimit Iᵒᵖ C))
  letI : L.Additive := L.additive_of_preserves_binary_products
  have hm : ∀ X, Mono (η.app X) := Mo418643.unit_mono Iᵒᵖ C
  have hs : ∀ X, IsSplitMono (η.app (R.obj X)) := Mo418643.unit_split_on_filler Iᵒᵖ C
  have hQ (S : ShortComplex (Iᵒᵖ ⥤ C)) (hS : S.ShortExact) :
      (S.map (Mo418643.quotient η)).ShortExact :=
    Mo418643.quotient_shortExact η hm hS (hS.map_of_exact (Mo418643.filler Iᵒᵖ C))
  have hterm (n : ℕ) (S : ShortComplex (Iᵒᵖ ⥤ C)) (hS : S.ShortExact) :
      (S.map (Mo418643.term η L n)).ShortExact :=
    Mo418643.fillerLimit_exact Iᵒᵖ C _
      (Mo418643.iterate_shortExact (Mo418643.quotient η) hQ hS n)
  let D := Mo418643.delta η L hm hterm
  refine ⟨D, ⟨(Mo418643.degreeZeroIso η L hm).symm⟩, ?_⟩
  exact Mo418643.universalOfEffacement η hm D (fun n X => Mo418643.vanishes η L hm hs X n)
