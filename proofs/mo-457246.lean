import OMAStatements.S_mo_457246

/-!
# Faithful bicartesian closed functor from the free bicartesian closed category to Set

We prove `OMA.S_mo_457246.main` via the skeletal category of finite sets
`S := FintypeCat.Skeleton.{0}`:
1. Equip `S` with explicit `CartesianMonoidalCategory`, `MonoidalClosed`, and
   `HasFiniteCoproducts` instances (using `mk 1`, `mk (m * n)`, and `mk (n ^ m)`).
2. Prove `IsBCCCFunctor` is closed under identity and composition.
3. Prove that any functor `F : S ⥤ D` into a bicartesian closed category `D` preserving
   finite products and finite coproducts automatically preserves exponentials
   (`MonoidalClosedFunctor F`), by induction on `A.len` using `0 ⟹ B ≅ 1`, `1 ⟹ B ≅ B`,
   and `(U ⨿ V) ⟹ B ≅ (U ⟹ B) ⊗ (V ⟹ B)`.
4. For any small bicartesian closed category `C`, construct the canonical BCCC functor
   `G_C : S ⥤ C` sending `X` to `∐ (fun _ : Fin X.len => 𝟙_ C)`, prove `IsBCCCFunctor G_C`,
   and prove every BCCC functor `H : S ⥤ C` is naturally isomorphic to `G_C`. Hence `S` is
   a small biinitial bicartesian closed category.
5. For any small biinitial bicartesian closed category `B`, biinitiality yields an
   equivalence `B ≌ S` whose functor is a BCCC functor; composing with
   `FintypeCat.Skeleton.incl ⋙ FintypeCat.incl : S ⥤ Type` yields a fully faithful
   bicartesian closed functor `B ⥤ Type`.
-/

namespace OMA.Mo457246

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed CartesianClosed
open OMA.S_mo_457246

private abbrev S := FintypeCat.Skeleton.{0}

private abbrev mkHom {X Y : S} (f : Fin X.len → Fin Y.len) : X ⟶ Y :=
  fun x => ⟨f x.down⟩

private lemma hom_ext_S {X Y : S} {f g : X ⟶ Y}
    (h : ∀ i : Fin X.len, (f ⟨i⟩).down = (g ⟨i⟩).down) : f = g := by
  funext ⟨i⟩
  exact congrArg ULift.up (h i)

private lemma comp_apply_S {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z) (i : Fin X.len) :
    ((f ≫ g) ⟨i⟩).down = (g ⟨(f ⟨i⟩).down⟩).down := rfl

/-! ### Section 1: Explicit BCCC structure on `S = FintypeCat.Skeleton.{0}` -/

private noncomputable instance instHasFiniteCoproductsS : HasFiniteCoproducts S where
  out _ := Adjunction.hasColimitsOfShape_of_equivalence FintypeCat.Skeleton.incl.{0}

private def isTerminalMkOne : IsTerminal (FintypeCat.Skeleton.mk 1 : S) :=
  IsTerminal.ofUniqueHom (fun _ => mkHom (fun _ => (0 : Fin 1)))
    (fun _ _ => hom_ext_S (fun _ => Subsingleton.elim (α := Fin 1) _ _))

private def isInitialMkZero : IsInitial (FintypeCat.Skeleton.mk 0 : S) :=
  IsInitial.ofUniqueHom (fun _ => mkHom (fun i => Fin.elim0 (i : Fin 0)))
    (fun _ _ => hom_ext_S (fun i => Fin.elim0 (i : Fin 0)))

private def termConeS : LimitCone (Functor.empty.{0} S) where
  cone := asEmptyCone (FintypeCat.Skeleton.mk 1)
  isLimit := isTerminalMkOne

private def prodConeS (A B : S) : LimitCone (pair A B) where
  cone := BinaryFan.mk
    (P := FintypeCat.Skeleton.mk (A.len * B.len))
    (mkHom (fun k : Fin (A.len * B.len) => (finProdFinEquiv.symm k).1))
    (mkHom (fun k : Fin (A.len * B.len) => (finProdFinEquiv.symm k).2))
  isLimit := BinaryFan.IsLimit.mk _
    (fun f g => mkHom (fun t => finProdFinEquiv ((f ⟨t⟩).down, (g ⟨t⟩).down)))
    (fun f g => hom_ext_S (fun t => by
      change (finProdFinEquiv.symm (finProdFinEquiv ((f ⟨t⟩).down, (g ⟨t⟩).down))).1 = _
      simp))
    (fun f g => hom_ext_S (fun t => by
      change (finProdFinEquiv.symm (finProdFinEquiv ((f ⟨t⟩).down, (g ⟨t⟩).down))).2 = _
      simp))
    (fun f g m hf hg => hom_ext_S (fun t => by
      have h1 : (finProdFinEquiv.symm (m ⟨t⟩).down).1 = (f ⟨t⟩).down :=
        congrArg (fun φ : _ ⟶ A => (φ ⟨t⟩).down) hf
      have h2 : (finProdFinEquiv.symm (m ⟨t⟩).down).2 = (g ⟨t⟩).down :=
        congrArg (fun φ : _ ⟶ B => (φ ⟨t⟩).down) hg
      change (m ⟨t⟩).down = finProdFinEquiv ((f ⟨t⟩).down, (g ⟨t⟩).down)
      rw [← h1, ← h2]
      exact (finProdFinEquiv.apply_symm_apply (m ⟨t⟩).down).symm))

private noncomputable instance instCartesianMonoidalS : CartesianMonoidalCategory S :=
  CartesianMonoidalCategory.ofChosenFiniteProducts termConeS prodConeS

private noncomputable def expEquiv (A B : S) :
    (Fin A.len → Fin B.len) ≃ Fin (Fintype.card (Fin A.len → Fin B.len)) :=
  Fintype.equivFin _

private noncomputable def expFunctor (A : S) : S ⥤ S where
  obj B := FintypeCat.Skeleton.mk (Fintype.card (Fin A.len → Fin B.len))
  map {B B'} h := mkHom (fun k => expEquiv A B' (fun a => (h ⟨(expEquiv A B).symm k a⟩).down))
  map_id B := hom_ext_S (fun k => by
    let k' : Fin (Fintype.card (Fin A.len → Fin B.len)) := k
    exact (expEquiv A B).apply_symm_apply k')
  map_comp {B C D} f g := hom_ext_S (fun k => by
    let k' : Fin (Fintype.card (Fin A.len → Fin B.len)) := k
    change expEquiv A D (fun a => (g ⟨(f ⟨(expEquiv A B).symm k' a⟩).down⟩).down) =
      expEquiv A D (fun a => (g ⟨(expEquiv A C).symm
        (expEquiv A C (fun a' => (f ⟨(expEquiv A B).symm k' a'⟩).down)) a⟩).down)
    simp)

private lemma fst_apply_S (A B : S) (k : Fin (A ⊗ B).len) :
    (fst A B ⟨k⟩).down = (finProdFinEquiv.symm (k : Fin (A.len * B.len))).1 := rfl

private lemma snd_apply_S (A B : S) (k : Fin (A ⊗ B).len) :
    (snd A B ⟨k⟩).down = (finProdFinEquiv.symm (k : Fin (A.len * B.len))).2 := rfl

private lemma lift_apply_S {T A B : S} (f : T ⟶ A) (g : T ⟶ B) (t : Fin T.len) :
    (lift f g ⟨t⟩).down = finProdFinEquiv ((f ⟨t⟩).down, (g ⟨t⟩).down) := by
  have h1 : (finProdFinEquiv.symm ((lift f g ⟨t⟩).down : Fin (A.len * B.len))).1 =
      (f ⟨t⟩).down :=
    congrArg (fun φ : T ⟶ A => (φ ⟨t⟩).down) (lift_fst f g)
  have h2 : (finProdFinEquiv.symm ((lift f g ⟨t⟩).down : Fin (A.len * B.len))).2 =
      (g ⟨t⟩).down :=
    congrArg (fun φ : T ⟶ B => (φ ⟨t⟩).down) (lift_snd f g)
  change ((lift f g ⟨t⟩).down : Fin (A.len * B.len)) = finProdFinEquiv ((f ⟨t⟩).down, (g ⟨t⟩).down)
  rw [← h1, ← h2]
  exact (finProdFinEquiv.apply_symm_apply _).symm

private lemma whiskerLeft_apply_S (A : S) {B B' : S} (g : B ⟶ B') (k : Fin (A ⊗ B).len) :
    ((A ◁ g) ⟨k⟩).down =
      finProdFinEquiv ((finProdFinEquiv.symm (k : Fin (A.len * B.len))).1,
        (g ⟨(finProdFinEquiv.symm (k : Fin (A.len * B.len))).2⟩).down) := by
  have h : A ◁ g = lift (fst A B) (snd A B ≫ g) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [h, lift_apply_S]
  rfl

private noncomputable def expAdj (A : S) : tensorLeft A ⊣ expFunctor A :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun B C =>
        { toFun := fun f =>
            mkHom (fun b => expEquiv A C (fun a => (f ⟨finProdFinEquiv (a, b)⟩).down))
          invFun := fun g =>
            mkHom (fun k : Fin (A.len * B.len) =>
              (expEquiv A C).symm ((g ⟨(finProdFinEquiv.symm k).2⟩).down)
                (finProdFinEquiv.symm k).1)
          left_inv := fun f => hom_ext_S (fun k => by
            let k' : Fin (A.len * B.len) := k
            change (expEquiv A C).symm
              (expEquiv A C (fun a => (f ⟨finProdFinEquiv (a, (finProdFinEquiv.symm k').2)⟩).down))
              (finProdFinEquiv.symm k').1 = (f ⟨k'⟩).down
            rw [(expEquiv A C).symm_apply_apply]
            exact congrArg (fun x => (f ⟨x⟩).down) (finProdFinEquiv.apply_symm_apply k'))
          right_inv := fun g => hom_ext_S (fun b => by
            let gb : Fin (Fintype.card (Fin A.len → Fin C.len)) := (g ⟨b⟩).down
            change expEquiv A C (fun a =>
              (expEquiv A C).symm ((g ⟨(finProdFinEquiv.symm (finProdFinEquiv (a, b))).2⟩).down)
                (finProdFinEquiv.symm (finProdFinEquiv (a, b))).1) = gb
            have hfun : (fun a => (expEquiv A C).symm
                ((g ⟨(finProdFinEquiv.symm (finProdFinEquiv (a, b))).2⟩).down)
                (finProdFinEquiv.symm (finProdFinEquiv (a, b))).1) = (expEquiv A C).symm gb := by
              funext a
              simp [gb]
            rw [hfun]
            exact (expEquiv A C).apply_symm_apply gb) }
      homEquiv_naturality_left_symm := fun {B' B C} f g => hom_ext_S (fun k => by
        change (expEquiv A C).symm
            ((g ⟨(f ⟨(finProdFinEquiv.symm (k : Fin (A.len * B'.len))).2⟩).down⟩).down)
            (finProdFinEquiv.symm (k : Fin (A.len * B'.len))).1 =
          (expEquiv A C).symm
            ((g ⟨(finProdFinEquiv.symm (((A ◁ f) ⟨k⟩).down : Fin (A.len * B.len))).2⟩).down)
            (finProdFinEquiv.symm (((A ◁ f) ⟨k⟩).down : Fin (A.len * B.len))).1
        rw [whiskerLeft_apply_S]
        simp only [Equiv.symm_apply_apply])
      homEquiv_naturality_right := fun {B C C'} f g => hom_ext_S (fun b => by
        change expEquiv A C' (fun a => (g ⟨(f ⟨finProdFinEquiv (a, b)⟩).down⟩).down) =
          expEquiv A C' (fun a => (g ⟨(expEquiv A C).symm
            (expEquiv A C (fun a' => (f ⟨finProdFinEquiv (a', b)⟩).down)) a⟩).down)
        simp) }

private noncomputable instance instMonoidalClosedS : MonoidalClosed S :=
  MonoidalClosed.mk (fun A => Closed.mk _ (expAdj A))

/-! ### Section 2: Identity and composition of `IsBCCCFunctor` -/

private lemma isBCCCFunctor_id (C : Type*) [Category C]
    [CartesianMonoidalCategory C] [MonoidalClosed C] [HasFiniteCoproducts C] :
    IsBCCCFunctor (𝟭 C) where
  preservesFiniteProducts := inferInstance
  preservesFiniteCoproducts := inferInstance
  monoidalClosedFunctor :=
    { comparison_iso := fun A => by
        have happ : ∀ B : C, IsIso ((expComparison (𝟭 C) A).natTrans.app B) := fun B => by
          have heq : (expComparison (𝟭 C) A).natTrans.app B = 𝟙 (A ⟹ B) := by
            apply uncurry_injective
            rw [uncurry_expComparison]
            have hpc : CartesianMonoidalCategory.prodComparison (𝟭 C) A (A ⟹ B) =
                𝟙 (A ⊗ (A ⟹ B)) := by
              apply CartesianMonoidalCategory.hom_ext <;>
                simp [CartesianMonoidalCategory.prodComparison]
            have hinv : inv (CartesianMonoidalCategory.prodComparison (𝟭 C) A (A ⟹ B)) =
                𝟙 (A ⊗ (A ⟹ B)) := by
              apply IsIso.inv_eq_of_hom_inv_id
              dsimp only [Functor.id_obj]
              rw [hpc, Category.comp_id]
            dsimp only [Functor.id_obj, Functor.id_map]
            rw [hinv, Category.id_comp]
            simp [uncurry_eq]
          rw [heq]
          exact ⟨⟨𝟙 (A ⟹ B), Category.id_comp _, Category.id_comp _⟩⟩
        exact NatIso.isIso_of_isIso_app _ }

private lemma isBCCCFunctor_comp
    {C : Type*} [Category.{0} C] [CartesianMonoidalCategory C] [MonoidalClosed C]
    [HasFiniteCoproducts C]
    {D : Type*} [Category.{0} D] [CartesianMonoidalCategory D] [MonoidalClosed D]
    [HasFiniteCoproducts D]
    {E : Type*} [Category.{0} E] [CartesianMonoidalCategory E] [MonoidalClosed E]
    [HasFiniteCoproducts E]
    {F : C ⥤ D} {G : D ⥤ E} (hF : IsBCCCFunctor F) (hG : IsBCCCFunctor G) :
    IsBCCCFunctor (F ⋙ G) := by
  have := hF.preservesFiniteProducts
  have := hF.preservesFiniteCoproducts
  have := hF.monoidalClosedFunctor
  have := hG.preservesFiniteProducts
  have := hG.preservesFiniteCoproducts
  have := hG.monoidalClosedFunctor
  refine ⟨inferInstance, inferInstance, ⟨fun A => ?_⟩⟩
  have happ : ∀ B : C, IsIso ((expComparison (F ⋙ G) A).natTrans.app B) := fun B => by
    have heq : (expComparison (F ⋙ G) A).natTrans.app B =
        G.map ((expComparison F A).natTrans.app B) ≫
          (expComparison G (F.obj A)).natTrans.app (F.obj B) := by
      apply uncurry_injective
      rw [uncurry_expComparison, uncurry_natural_left, uncurry_expComparison]
      dsimp only [Functor.comp_obj, Functor.comp_map]
      have hnat : G.obj (F.obj A) ◁ G.map ((expComparison F A).natTrans.app B) ≫
          inv (CartesianMonoidalCategory.prodComparison G (F.obj A) (F.obj A ⟹ F.obj B)) =
          inv (CartesianMonoidalCategory.prodComparison G (F.obj A) (F.obj (A ⟹ B))) ≫
            G.map (F.obj A ◁ (expComparison F A).natTrans.app B) :=
        (prodComparison_inv_natural_whiskerLeft G (A := F.obj A)
          ((expComparison F A).natTrans.app B)).symm
      rw [reassoc_of% hnat, ← G.map_comp, expComparison_ev, G.map_comp]
      have hinv : inv (CartesianMonoidalCategory.prodComparison (F ⋙ G) A (A ⟹ B)) =
          inv (CartesianMonoidalCategory.prodComparison G (F.obj A) (F.obj (A ⟹ B))) ≫
            G.map (inv (CartesianMonoidalCategory.prodComparison F A (A ⟹ B))) := by
        apply IsIso.inv_eq_of_hom_inv_id
        rw [CartesianMonoidalCategory.prodComparison_comp]
        simp
      rw [hinv, Category.assoc]
    rw [heq]
    have : IsIso ((expComparison F A).natTrans.app B) := inferInstance
    have : IsIso ((expComparison G (F.obj A)).natTrans.app (F.obj B)) := inferInstance
    infer_instance
  exact NatIso.isIso_of_isIso_app _

/-! ### Section 3: Automatic exponential preservation on `S` -/

private def swap {C : Type*} [Category C] [CartesianMonoidalCategory C] (X Y : C) :
    X ⊗ Y ≅ Y ⊗ X where
  hom := lift (snd X Y) (fst X Y)
  inv := lift (snd Y X) (fst Y X)
  hom_inv_id := by apply CartesianMonoidalCategory.hom_ext <;> simp
  inv_hom_id := by apply CartesianMonoidalCategory.hom_ext <;> simp

private lemma swap_natural_left {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {X X' : C} (f : X ⟶ X') (Y : C) :
    (f ▷ Y) ≫ (swap X' Y).hom = (swap X Y).hom ≫ (Y ◁ f) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [swap]

private lemma swap_natural_right {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (X : C) {Y Y' : C} (g : Y ⟶ Y') :
    (X ◁ g) ≫ (swap X Y').hom = (swap X Y).hom ≫ (g ▷ X) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [swap]

private lemma swap_symm {C : Type*} [Category C] [CartesianMonoidalCategory C] (X Y : C) :
    (swap X Y).hom ≫ (swap Y X).hom = 𝟙 (X ⊗ Y) :=
  (swap X Y).hom_inv_id

private noncomputable def powZeroIso {C : Type*} [Category C]
    [CartesianMonoidalCategory C] [MonoidalClosed C] {I : C} (t : IsInitial I) (B : C) :
    (I ⟹ B) ≅ 𝟙_ C where
  hom := toUnit _
  inv := curry ((swap I (𝟙_ C)).hom ≫ (zeroMul t).hom ≫ t.to B)
  hom_inv_id := by
    apply uncurry_injective
    have hI : IsInitial (I ⊗ (I ⟹ B)) :=
      t.ofIso ((swap I (I ⟹ B)).trans (zeroMul t)).symm
    exact hI.hom_ext _ _
  inv_hom_id := toUnit_unique _ _

private lemma isIso_of_isTerminal {C : Type*} [Category C] {X Y : C}
    (hX : IsTerminal X) (hY : IsTerminal Y) (f : X ⟶ Y) : IsIso f := by
  have heq : f = (hX.uniqueUpToIso hY).hom := hY.hom_ext _ _
  rw [heq]; infer_instance

private noncomputable def isoUnitExp {C : Type*} [Category C]
    [CartesianMonoidalCategory C] [MonoidalClosed C] (W : C) : (𝟙_ C ⟹ W) ≅ W where
  hom := (λ_ (𝟙_ C ⟹ W)).inv ≫ (ihom.ev (𝟙_ C)).app W
  inv := curry (λ_ W).hom
  hom_inv_id := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    rw [leftUnitor_naturality, Iso.hom_inv_id_assoc]
    simp [uncurry_eq]
  inv_hom_id := by
    rw [← Category.assoc, leftUnitor_inv_naturality, Category.assoc]
    change (λ_ W).inv ≫ uncurry (curry (λ_ W).hom) = 𝟙 W
    rw [uncurry_curry, Iso.inv_hom_id]

private lemma isIso_ev_unit {C : Type*} [Category C]
    [CartesianMonoidalCategory C] [MonoidalClosed C] (W : C) :
    IsIso ((ihom.ev (𝟙_ C)).app W) := by
  have heq : (ihom.ev (𝟙_ C)).app W = (λ_ (𝟙_ C ⟹ W)).hom ≫ (isoUnitExp W).hom := by
    simp [isoUnitExp]
  rw [heq]; infer_instance

private lemma isIso_ev_of_isTerminal {C : Type*} [Category C]
    [CartesianMonoidalCategory C] [MonoidalClosed C] {T : C} (hT : IsTerminal T) (W : C) :
    IsIso ((ihom.ev T).app W) := by
  let e : T ≅ 𝟙_ C := hT.uniqueUpToIso isTerminalTensorUnit
  have heq : (ihom.ev T).app W =
      (e.hom ▷ (T ⟹ W)) ≫ (𝟙_ C ◁ (pre e.inv).app W) ≫ (ihom.ev (𝟙_ C)).app W := by
    have h1 : (𝟙_ C ◁ (pre e.inv).app W) ≫ (ihom.ev (𝟙_ C)).app W =
        (e.inv ▷ (T ⟹ W)) ≫ (ihom.ev T).app W := by
      simpa [uncurry_eq] using uncurry_pre e.inv W
    rw [h1, ← comp_whiskerRight_assoc, e.hom_inv_id, id_whiskerRight, Category.id_comp]
  rw [heq]
  have : IsIso ((ihom.ev (𝟙_ C)).app W) := isIso_ev_unit W
  have : IsIso (pre e.inv) := by
    refine ⟨⟨pre e.hom, ?_, ?_⟩⟩
    · rw [← pre_map, e.hom_inv_id, pre_id]
    · rw [← pre_map, e.inv_hom_id, pre_id]
  infer_instance

private lemma isIso_expCoprod {C : Type*} [Category C]
    [CartesianMonoidalCategory C] [MonoidalClosed C]
    {U V P : C} (iU : U ⟶ P) (iV : V ⟶ P)
    (hc : IsColimit (BinaryCofan.mk (P := P) iU iV)) (W : C) :
    IsIso (lift ((pre iU).app W) ((pre iV).app W)) := by
  let Z : C := (U ⟹ W) ⊗ (V ⟹ W)
  let hom : (P ⟹ W) ⟶ Z := lift ((pre iU).app W) ((pre iV).app W)
  let hU : Z ⊗ U ⟶ W := (fst _ _ ▷ U) ≫ (swap (U ⟹ W) U).hom ≫ (ihom.ev U).app W
  let hV : Z ⊗ V ⟶ W := (snd _ _ ▷ V) ≫ (swap (V ⟹ W) V).hom ≫ (ihom.ev V).app W
  let d : P ⟶ (Z ⟹ W) := BinaryCofan.IsColimit.desc hc (curry hU) (curry hV)
  let inv : Z ⟶ (P ⟹ W) := curry ((swap P Z).hom ≫ uncurry d)
  have hfacU : iU ≫ d = curry hU :=
    hc.fac (BinaryCofan.mk (curry hU) (curry hV)) ⟨WalkingPair.left⟩
  have hfacV : iV ≫ d = curry hV :=
    hc.fac (BinaryCofan.mk (curry hU) (curry hV)) ⟨WalkingPair.right⟩
  refine ⟨⟨inv, ?_, ?_⟩⟩
  · apply uncurry_injective
    change uncurry (hom ≫ inv) = uncurry (𝟙 (P ⟹ W))
    rw [uncurry_natural_left]
    change (P ◁ hom) ≫ uncurry (curry ((swap P Z).hom ≫ uncurry d)) = uncurry (𝟙 (P ⟹ W))
    rw [uncurry_curry, uncurry_eq (𝟙 (P ⟹ W)), whiskerLeft_id, Category.id_comp]
    rw [← Category.assoc, swap_natural_right, Category.assoc]
    rw [← cancel_epi (swap (P ⟹ W) P).hom, ← Category.assoc, swap_symm, Category.id_comp]
    apply curry_injective
    have hL : curry ((hom ▷ P) ≫ uncurry d) = d ≫ (pre hom).app W := by
      apply uncurry_injective
      rw [uncurry_curry, uncurry_natural_left, uncurry_pre]
      rw [whisker_exchange_assoc, uncurry_eq]
    rw [hL]
    apply BinaryCofan.IsColimit.hom_ext hc
    · change iU ≫ d ≫ (pre hom).app W = iU ≫ curry ((swap (P ⟹ W) P).hom ≫ (ihom.ev P).app W)
      apply uncurry_injective
      rw [← Category.assoc, hfacU, uncurry_natural_left, uncurry_pre]
      rw [whisker_exchange_assoc, ← uncurry_eq, uncurry_curry]
      dsimp only [hU, hom]
      rw [← comp_whiskerRight_assoc, lift_fst]
      rw [← Category.assoc, swap_natural_left, Category.assoc]
      rw [← uncurry_eq, uncurry_pre]
      rw [uncurry_natural_left, uncurry_curry]
      rw [← Category.assoc, ← swap_natural_right, Category.assoc]
    · change iV ≫ d ≫ (pre hom).app W = iV ≫ curry ((swap (P ⟹ W) P).hom ≫ (ihom.ev P).app W)
      apply uncurry_injective
      rw [← Category.assoc, hfacV, uncurry_natural_left, uncurry_pre]
      rw [whisker_exchange_assoc, ← uncurry_eq, uncurry_curry]
      dsimp only [hV, hom]
      rw [← comp_whiskerRight_assoc, lift_snd]
      rw [← Category.assoc, swap_natural_left, Category.assoc]
      rw [← uncurry_eq, uncurry_pre]
      rw [uncurry_natural_left, uncurry_curry]
      rw [← Category.assoc, ← swap_natural_right, Category.assoc]
  · apply CartesianMonoidalCategory.hom_ext
    · change (inv ≫ hom) ≫ fst _ _ = 𝟙 Z ≫ fst _ _
      rw [Category.assoc, lift_fst, Category.id_comp]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_pre, whisker_exchange_assoc, ← uncurry_eq]
      dsimp only [inv]
      rw [uncurry_curry, ← Category.assoc, swap_natural_left, Category.assoc]
      rw [← uncurry_natural_left, hfacU, uncurry_curry]
      dsimp only [hU]
      rw [← Category.assoc, ← swap_natural_right, Category.assoc]
      rw [← Category.assoc ((swap U (U ⟹ W)).hom), swap_symm, Category.id_comp, uncurry_eq]
    · change (inv ≫ hom) ≫ snd _ _ = 𝟙 Z ≫ snd _ _
      rw [Category.assoc, lift_snd, Category.id_comp]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_pre, whisker_exchange_assoc, ← uncurry_eq]
      dsimp only [inv]
      rw [uncurry_curry, ← Category.assoc, swap_natural_left, Category.assoc]
      rw [← uncurry_natural_left, hfacV, uncurry_curry]
      dsimp only [hV]
      rw [← Category.assoc, ← swap_natural_right, Category.assoc]
      rw [← Category.assoc ((swap V (V ⟹ W)).hom), swap_symm, Category.id_comp, uncurry_eq]

private def succInl (m : ℕ) : FintypeCat.Skeleton.mk m ⟶ (FintypeCat.Skeleton.mk (m + 1) : S) :=
  mkHom (fun i : Fin m => finSumFinEquiv (Sum.inl i))

private def succInr (m : ℕ) : FintypeCat.Skeleton.mk 1 ⟶ (FintypeCat.Skeleton.mk (m + 1) : S) :=
  mkHom (fun j : Fin 1 => finSumFinEquiv (Sum.inr j))

private def succBinaryCofanIsColimit (m : ℕ) :
    IsColimit (BinaryCofan.mk (P := FintypeCat.Skeleton.mk (m + 1)) (succInl m) (succInr m)) :=
  BinaryCofan.IsColimit.mk _
    (fun f g => mkHom (fun k : Fin (m + 1) =>
      match finSumFinEquiv.symm k with
      | Sum.inl i => (f ⟨i⟩).down
      | Sum.inr j => (g ⟨j⟩).down))
    (fun f g => hom_ext_S (fun i => by
      let i' : Fin m := i
      change (match finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i')) with
        | Sum.inl i'' => (f ⟨i''⟩).down
        | Sum.inr j => (g ⟨j⟩).down) = (f ⟨i'⟩).down
      simp))
    (fun f g => hom_ext_S (fun j => by
      let j' : Fin 1 := j
      change (match finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j')) with
        | Sum.inl i => (f ⟨i⟩).down
        | Sum.inr j'' => (g ⟨j''⟩).down) = (g ⟨j'⟩).down
      simp))
    (fun f g h hf hg => hom_ext_S (fun k => by
      let k' : Fin (m + 1) := k
      change (h ⟨k'⟩).down = match finSumFinEquiv.symm k' with
        | Sum.inl i => (f ⟨i⟩).down
        | Sum.inr j => (g ⟨j⟩).down
      cases hk : finSumFinEquiv.symm k' with
      | inl i =>
        have hk' : k' = finSumFinEquiv (Sum.inl i) := by
          simpa [hk] using (finSumFinEquiv.apply_symm_apply k').symm
        have hi : (h ⟨finSumFinEquiv (Sum.inl i)⟩).down = (f ⟨i⟩).down :=
          congrArg (fun φ : FintypeCat.Skeleton.mk m ⟶ _ => (φ ⟨i⟩).down) hf
        rw [hk']; exact hi
      | inr j =>
        have hk' : k' = finSumFinEquiv (Sum.inr j) := by
          simpa [hk] using (finSumFinEquiv.apply_symm_apply k').symm
        have hj : (h ⟨finSumFinEquiv (Sum.inr j)⟩).down = (g ⟨j⟩).down :=
          congrArg (fun φ : FintypeCat.Skeleton.mk 1 ⟶ _ => (φ ⟨j⟩).down) hg
        rw [hk']; exact hj))

private lemma expComparison_whiskerLeft_app
    {C : Type*} [Category.{0} C] [CartesianMonoidalCategory C] [MonoidalClosed C]
    {D : Type*} [Category.{0} D] [CartesianMonoidalCategory D] [MonoidalClosed D]
    (F : C ⥤ D) [PreservesLimitsOfShape (Discrete WalkingPair) F]
    {A' A : C} (f : A' ⟶ A) (B : C) :
    (expComparison F A).natTrans.app B ≫ (pre (F.map f)).app (F.obj B) =
      F.map ((pre f).app B) ≫ (expComparison F A').natTrans.app B := by
  have h := congrArg (fun sq => sq.natTrans.app B) (expComparison_whiskerLeft F f)
  simpa [TwoSquare.whiskerBottom, TwoSquare.whiskerTop] using h

private lemma monoidalClosedFunctor_of_skeleton
    {D : Type*} [Category.{0} D] [CartesianMonoidalCategory D] [MonoidalClosed D]
    [HasFiniteCoproducts D]
    (F : S ⥤ D) [PreservesFiniteProducts F] [PreservesFiniteCoproducts F] :
    MonoidalClosedFunctor F := by
  refine ⟨fun A => ?_⟩
  have happ : ∀ B : S, IsIso ((expComparison F A).natTrans.app B) := by
    intro B
    rcases A with ⟨m⟩
    change IsIso ((expComparison F (FintypeCat.Skeleton.mk m)).natTrans.app B)
    have h1 : IsIso ((expComparison F (FintypeCat.Skeleton.mk 1)).natTrans.app B) := by
      have hT_S : IsTerminal (FintypeCat.Skeleton.mk 1 : S) := isTerminalMkOne
      have hT_D : IsTerminal (F.obj (FintypeCat.Skeleton.mk 1)) :=
        hT_S.isTerminalObj F _
      have : IsIso ((ihom.ev (FintypeCat.Skeleton.mk 1)).app B) :=
        isIso_ev_of_isTerminal hT_S B
      have : IsIso ((ihom.ev (F.obj (FintypeCat.Skeleton.mk 1))).app (F.obj B)) :=
        isIso_ev_of_isTerminal hT_D (F.obj B)
      have hw : IsIso (F.obj (FintypeCat.Skeleton.mk 1) ◁
          (expComparison F (FintypeCat.Skeleton.mk 1)).natTrans.app B) := by
        have heq : (F.obj (FintypeCat.Skeleton.mk 1) ◁
            (expComparison F (FintypeCat.Skeleton.mk 1)).natTrans.app B) =
            (inv (CartesianMonoidalCategory.prodComparison F _ _) ≫
              F.map ((ihom.ev (FintypeCat.Skeleton.mk 1)).app B)) ≫
              inv ((ihom.ev (F.obj (FintypeCat.Skeleton.mk 1))).app (F.obj B)) := by
          rw [IsIso.eq_comp_inv, expComparison_ev]
        rw [heq]; infer_instance
      let e : F.obj (FintypeCat.Skeleton.mk 1) ≅ 𝟙_ D :=
        hT_D.uniqueUpToIso isTerminalTensorUnit
      have hunit : IsIso (𝟙_ D ◁
          (expComparison F (FintypeCat.Skeleton.mk 1)).natTrans.app B) := by
        have heq : (𝟙_ D ◁ (expComparison F (FintypeCat.Skeleton.mk 1)).natTrans.app B) =
            (e.inv ▷ _) ≫ (F.obj (FintypeCat.Skeleton.mk 1) ◁
              (expComparison F (FintypeCat.Skeleton.mk 1)).natTrans.app B) ≫ (e.hom ▷ _) := by
          rw [← whisker_exchange_assoc, ← comp_whiskerRight, e.inv_hom_id,
            id_whiskerRight, Category.comp_id]
        rw [heq]; infer_instance
      have hc : (expComparison F (FintypeCat.Skeleton.mk 1)).natTrans.app B =
          (λ_ _).inv ≫ (𝟙_ D ◁ (expComparison F (FintypeCat.Skeleton.mk 1)).natTrans.app B) ≫
            (λ_ _).hom := by
        rw [leftUnitor_naturality, Iso.inv_hom_id_assoc]
      rw [hc]; infer_instance
    induction m with
    | zero =>
      have hI_S : IsInitial (FintypeCat.Skeleton.mk 0 : S) := isInitialMkZero
      have hI_D : IsInitial (F.obj (FintypeCat.Skeleton.mk 0)) := hI_S.isInitialObj F _
      have hT_src : IsTerminal (F.obj (FintypeCat.Skeleton.mk 0 ⟹ B)) :=
        (isTerminalTensorUnit.ofIso (powZeroIso hI_S B).symm).isTerminalObj F _
      have hT_tgt : IsTerminal (F.obj (FintypeCat.Skeleton.mk 0) ⟹ F.obj B) :=
        isTerminalTensorUnit.ofIso (powZeroIso hI_D (F.obj B)).symm
      exact isIso_of_isTerminal hT_src hT_tgt _
    | succ m ih =>
      let c := BinaryCofan.mk (P := FintypeCat.Skeleton.mk (m + 1)) (succInl m) (succInr m)
      have hc : IsColimit c := succBinaryCofanIsColimit m
      have hFmap : IsColimit (F.mapCocone c) := isColimitOfPreserves F hc
      let mkCocone : ∀ {T : D},
          (F.obj (FintypeCat.Skeleton.mk m) ⟶ T) →
          (F.obj (FintypeCat.Skeleton.mk 1) ⟶ T) →
          Cocone (pair (FintypeCat.Skeleton.mk m) (FintypeCat.Skeleton.mk 1) ⋙ F) :=
        fun {T} f g => Cocone.mk T
          { app := fun j => match j with
              | ⟨WalkingPair.left⟩ => f
              | ⟨WalkingPair.right⟩ => g
            naturality := by
              intro ⟨j₁⟩ ⟨j₂⟩ h
              have hj : j₁ = j₂ := Discrete.eq_of_hom h
              subst hj
              cases j₁ <;> simp }
      have hFc : IsColimit (BinaryCofan.mk (P := F.obj (FintypeCat.Skeleton.mk (m + 1)))
          (F.map (succInl m)) (F.map (succInr m))) := BinaryCofan.IsColimit.mk _
        (fun f g => hFmap.desc (mkCocone f g))
        (fun f g => hFmap.fac (mkCocone f g) ⟨WalkingPair.left⟩)
        (fun f g => hFmap.fac (mkCocone f g) ⟨WalkingPair.right⟩)
        (fun f g t hf hg => by
          refine hFmap.uniq (mkCocone f g) t (fun ⟨j⟩ => ?_)
          cases j
          · exact hf
          · exact hg)
      have : IsIso (lift ((pre (succInl m)).app B) ((pre (succInr m)).app B)) :=
        isIso_expCoprod (succInl m) (succInr m) hc B
      have : IsIso (lift ((pre (F.map (succInl m))).app (F.obj B))
          ((pre (F.map (succInr m))).app (F.obj B))) :=
        isIso_expCoprod (F.map (succInl m)) (F.map (succInr m)) hFc (F.obj B)
      have : IsIso ((expComparison F (FintypeCat.Skeleton.mk m)).natTrans.app B) := ih
      have : IsIso ((expComparison F (FintypeCat.Skeleton.mk 1)).natTrans.app B) := h1
      have hsq : (expComparison F (FintypeCat.Skeleton.mk (m + 1))).natTrans.app B ≫
          lift ((pre (F.map (succInl m))).app (F.obj B))
            ((pre (F.map (succInr m))).app (F.obj B)) =
          F.map (lift ((pre (succInl m)).app B) ((pre (succInr m)).app B)) ≫
            CartesianMonoidalCategory.prodComparison F
              (FintypeCat.Skeleton.mk m ⟹ B) (FintypeCat.Skeleton.mk 1 ⟹ B) ≫
            ((expComparison F (FintypeCat.Skeleton.mk m)).natTrans.app B ⊗ₘ
              (expComparison F (FintypeCat.Skeleton.mk 1)).natTrans.app B) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, Category.assoc, Category.assoc]
          have htf : ((expComparison F (FintypeCat.Skeleton.mk m)).natTrans.app B ⊗ₘ
              (expComparison F (FintypeCat.Skeleton.mk 1)).natTrans.app B) ≫
              fst (F.obj (FintypeCat.Skeleton.mk m) ⟹ F.obj B)
                (F.obj (FintypeCat.Skeleton.mk 1) ⟹ F.obj B) =
              fst _ _ ≫ (expComparison F (FintypeCat.Skeleton.mk m)).natTrans.app B :=
            tensorHom_fst _ _
          rw [htf, ← Category.assoc (CartesianMonoidalCategory.prodComparison _ _ _)]
          dsimp only [Functor.comp_obj]
          rw [CartesianMonoidalCategory.prodComparison_fst, ← F.map_comp_assoc, lift_fst]
          exact expComparison_whiskerLeft_app F (succInl m) B
        · rw [Category.assoc, lift_snd, Category.assoc, Category.assoc]
          have hts : ((expComparison F (FintypeCat.Skeleton.mk m)).natTrans.app B ⊗ₘ
              (expComparison F (FintypeCat.Skeleton.mk 1)).natTrans.app B) ≫
              snd (F.obj (FintypeCat.Skeleton.mk m) ⟹ F.obj B)
                (F.obj (FintypeCat.Skeleton.mk 1) ⟹ F.obj B) =
              snd _ _ ≫ (expComparison F (FintypeCat.Skeleton.mk 1)).natTrans.app B :=
            tensorHom_snd _ _
          rw [hts, ← Category.assoc (CartesianMonoidalCategory.prodComparison _ _ _)]
          dsimp only [Functor.comp_obj]
          rw [CartesianMonoidalCategory.prodComparison_snd, ← F.map_comp_assoc, lift_snd]
          exact expComparison_whiskerLeft_app F (succInr m) B
      have hcomp_iso : IsIso ((expComparison F (FintypeCat.Skeleton.mk (m + 1))).natTrans.app B ≫
          lift ((pre (F.map (succInl m))).app (F.obj B))
            ((pre (F.map (succInr m))).app (F.obj B))) := by
        rw [hsq]; infer_instance
      exact IsIso.of_isIso_comp_right
        ((expComparison F (FintypeCat.Skeleton.mk (m + 1))).natTrans.app B)
        (lift ((pre (F.map (succInl m))).app (F.obj B))
          ((pre (F.map (succInr m))).app (F.obj B)))
  exact NatIso.isIso_of_isIso_app _

/-! ### Section 4: Canonical BCCC functor `G_C : S ⥤ C` and biinitiality of `S` -/

section CanonicalFunctor

variable (C : Type) [SmallCategory C]
  [CartesianMonoidalCategory C] [HasFiniteCoproducts C]

private noncomputable def canonFunctor : S ⥤ C where
  obj X := ∐ (fun _ : Fin X.len => (𝟙_ C : C))
  map {X Y} f :=
    Sigma.desc (fun i : Fin X.len => Sigma.ι (fun _ : Fin Y.len => (𝟙_ C : C)) (f ⟨i⟩).down)
  map_id X := by
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_desc, Category.comp_id]
    rfl
  map_comp {X Y Z} f g := by
    apply Sigma.hom_ext
    intro i
    simp [comp_apply_S]

private lemma canonFunctor_preservesFiniteCoproducts :
    PreservesFiniteCoproducts (canonFunctor C) := by
  refine ⟨fun m => ⟨fun {K} => ?_⟩⟩
  let X : Fin m → S := fun j => K.obj ⟨j⟩
  let P : S := FintypeCat.Skeleton.mk (Fintype.card (Σ j : Fin m, Fin (X j).len))
  let e : (Σ j : Fin m, Fin (X j).len) ≃ Fin P.len := Fintype.equivFin _
  let c : Cofan X := Cofan.mk P (fun j => mkHom (fun i => e ⟨j, i⟩))
  have hc : IsColimit c := Cofan.IsColimit.mk c
    (fun t => mkHom (fun p : Fin P.len => (t.inj (e.symm p).1 ⟨(e.symm p).2⟩).down))
    (fun t j => hom_ext_S (fun i => by
      change (t.inj (e.symm (e ⟨j, i⟩)).1 ⟨(e.symm (e ⟨j, i⟩)).2⟩).down = (t.inj j ⟨i⟩).down
      rw [e.symm_apply_apply]))
    (fun t h hh => hom_ext_S (fun p => by
      change (h ⟨p⟩).down = (t.inj (e.symm p).1 ⟨(e.symm p).2⟩).down
      rcases hsym : e.symm p with ⟨j, i⟩
      have hp : p = e ⟨j, i⟩ := by simpa [hsym] using (e.apply_symm_apply p).symm
      have hj : (h ⟨e ⟨j, i⟩⟩).down = (t.inj j ⟨i⟩).down :=
        congrArg (fun φ : X j ⟶ _ => (φ ⟨i⟩).down) (hh j)
      rw [hp]; exact hj))
  have hGc : IsColimit ((canonFunctor C).mapCocone c) := IsColimit.mk
    (fun t => Sigma.desc (fun p : Fin P.len =>
      Sigma.ι (fun _ : Fin (X (e.symm p).1).len => (𝟙_ C : C)) (e.symm p).2 ≫
        t.ι.app ⟨(e.symm p).1⟩))
    (fun t ⟨j⟩ => by
      dsimp only [canonFunctor, Functor.mapCocone_ι_app]
      apply Sigma.hom_ext
      intro i
      rw [Sigma.ι_desc_assoc]
      change Sigma.ι (fun _ : Fin P.len => (𝟙_ C : C)) (e ⟨j, i⟩) ≫ _ = _
      rw [Sigma.ι_desc]
      generalize hji : e.symm (e ⟨j, i⟩) = ji
      rw [e.symm_apply_apply] at hji
      subst hji
      rfl)
    (fun t h hh => by
      dsimp only [canonFunctor] at h ⊢
      apply Sigma.hom_ext
      intro p
      rcases hsym : e.symm p with ⟨j, i⟩
      have hp : p = e ⟨j, i⟩ := by simpa [hsym] using (e.apply_symm_apply p).symm
      have hj := congrArg (fun φ => Sigma.ι (fun _ : Fin (X j).len => (𝟙_ C : C)) i ≫ φ)
        (hh ⟨j⟩)
      dsimp only [canonFunctor, Functor.mapCocone_ι_app] at hj
      rw [Sigma.ι_desc_assoc] at hj
      rw [Sigma.ι_desc, hsym, hp]
      exact hj)
  have : PreservesColimit (Discrete.functor (K.obj ∘ Discrete.mk)) (canonFunctor C) :=
    preservesColimit_of_preserves_colimit_cocone hc hGc
  exact preservesColimit_of_iso_diagram (canonFunctor C) (Discrete.natIsoFunctor (F := K)).symm

private lemma canonFunctor_preservesTerminal :
    PreservesLimitsOfShape (Discrete PEmpty.{1}) (canonFunctor C) := by
  have hG1 : IsTerminal ((canonFunctor C).obj (FintypeCat.Skeleton.mk 1)) := by
    let z0 : Fin (FintypeCat.Skeleton.mk 1).len := (0 : Fin 1)
    let e : (∐ fun _ : Fin (FintypeCat.Skeleton.mk 1).len => (𝟙_ C : C)) ≅ 𝟙_ C :=
      { hom := Sigma.desc (fun _ => 𝟙 (𝟙_ C))
        inv := Sigma.ι (fun _ : Fin (FintypeCat.Skeleton.mk 1).len => (𝟙_ C : C)) z0
        hom_inv_id := by
          apply Sigma.hom_ext
          intro i
          rw [Sigma.ι_desc_assoc, Category.id_comp, Category.comp_id]
          have hi : i = z0 := Fin.eq_zero (i : Fin 1)
          rw [hi]
        inv_hom_id := by rw [Sigma.ι_desc] }
    exact isTerminalTensorUnit.ofIso e.symm
  have hGc : IsLimit ((canonFunctor C).mapCone (asEmptyCone (FintypeCat.Skeleton.mk 1))) :=
    IsLimit.mk (fun s => hG1.from s.pt) (fun _ j => j.as.elim) (fun _ _ _ => hG1.hom_ext _ _)
  have : PreservesLimit (Functor.empty.{0} S) (canonFunctor C) :=
    preservesLimit_of_preserves_limit_cone isTerminalMkOne hGc
  refine ⟨fun {K} => ?_⟩
  exact preservesLimit_of_iso_diagram (canonFunctor C) (Functor.emptyExt (Functor.empty.{0} S) K)

private lemma canonFunctor_preservesBinaryProducts [MonoidalClosed C] :
    PreservesLimitsOfShape (Discrete WalkingPair) (canonFunctor C) := by
  refine ⟨fun {K} => ?_⟩
  let A : S := K.obj ⟨WalkingPair.left⟩
  let B : S := K.obj ⟨WalkingPair.right⟩
  let c := prodConeS A B
  let fA : (∐ fun _ : Fin (A ⊗ B).len => (𝟙_ C : C)) ⟶ (∐ fun _ : Fin A.len => (𝟙_ C : C)) :=
    (canonFunctor C).map (fst A B)
  let fB : (∐ fun _ : Fin (A ⊗ B).len => (𝟙_ C : C)) ⟶ (∐ fun _ : Fin B.len => (𝟙_ C : C)) :=
    (canonFunctor C).map (snd A B)
  let hom : (∐ fun _ : Fin (A ⊗ B).len => (𝟙_ C : C)) ⟶
      (∐ fun _ : Fin A.len => (𝟙_ C : C)) ⊗ (∐ fun _ : Fin B.len => (𝟙_ C : C)) :=
    lift fA fB
  let inv : (∐ fun _ : Fin A.len => (𝟙_ C : C)) ⊗ (∐ fun _ : Fin B.len => (𝟙_ C : C)) ⟶
      (∐ fun _ : Fin (A ⊗ B).len => (𝟙_ C : C)) :=
    uncurry (Sigma.desc (fun j : Fin B.len =>
      curry ((ρ_ (∐ fun _ : Fin A.len => (𝟙_ C : C))).hom ≫
        Sigma.desc (fun i : Fin A.len =>
          Sigma.ι (fun _ : Fin (A ⊗ B).len => (𝟙_ C : C)) (finProdFinEquiv (i, j))))))
  have hinv_step : ∀ (i : Fin A.len) (j : Fin B.len),
      (Sigma.ι (fun _ : Fin A.len => (𝟙_ C : C)) i ⊗ₘ
        Sigma.ι (fun _ : Fin B.len => (𝟙_ C : C)) j) ≫ inv =
        (ρ_ (𝟙_ C)).hom ≫
          Sigma.ι (fun _ : Fin (A ⊗ B).len => (𝟙_ C : C)) (finProdFinEquiv (i, j)) := by
    intro i j
    rw [MonoidalCategory.tensorHom_def, Category.assoc]
    have h1 : ((∐ fun _ : Fin A.len => (𝟙_ C : C)) ◁
          Sigma.ι (fun _ : Fin B.len => (𝟙_ C : C)) j) ≫ inv =
        (ρ_ (∐ fun _ : Fin A.len => (𝟙_ C : C))).hom ≫
          Sigma.desc (fun i' : Fin A.len =>
            Sigma.ι (fun _ : Fin (A ⊗ B).len => (𝟙_ C : C)) (finProdFinEquiv (i', j))) := by
      dsimp only [inv]
      rw [← uncurry_natural_left, Sigma.ι_desc, uncurry_curry]
    rw [h1, rightUnitor_naturality_assoc, Sigma.ι_desc]
  have hhom_inv : hom ≫ inv = 𝟙 (∐ fun _ : Fin (A ⊗ B).len => (𝟙_ C : C)) := by
    apply Sigma.hom_ext
    intro k
    let k' : Fin (A.len * B.len) := k
    have hk : Sigma.ι (fun _ : Fin (A ⊗ B).len => (𝟙_ C : C)) k' ≫ hom =
        (ρ_ (𝟙_ C)).inv ≫
          (Sigma.ι (fun _ : Fin A.len => (𝟙_ C : C)) (finProdFinEquiv.symm k').1 ⊗ₘ
            Sigma.ι (fun _ : Fin B.len => (𝟙_ C : C)) (finProdFinEquiv.symm k').2) := by
      apply CartesianMonoidalCategory.hom_ext
      · dsimp only [hom]
        rw [Category.assoc, lift_fst, Category.assoc, tensorHom_fst, ← Category.assoc]
        rw [toUnit_unique ((ρ_ (𝟙_ C)).inv ≫ fst (𝟙_ C) (𝟙_ C)) (𝟙 (𝟙_ C)), Category.id_comp]
        exact Sigma.ι_desc _ _
      · dsimp only [hom]
        rw [Category.assoc, lift_snd, Category.assoc, tensorHom_snd, ← Category.assoc]
        rw [toUnit_unique ((ρ_ (𝟙_ C)).inv ≫ snd (𝟙_ C) (𝟙_ C)) (𝟙 (𝟙_ C)), Category.id_comp]
        exact Sigma.ι_desc _ _
    change Sigma.ι (fun _ : Fin (A ⊗ B).len => (𝟙_ C : C)) k' ≫ hom ≫ inv =
      Sigma.ι (fun _ : Fin (A ⊗ B).len => (𝟙_ C : C)) k' ≫ 𝟙 _
    rw [← Category.assoc, hk, Category.assoc, hinv_step, Iso.inv_hom_id_assoc, Category.comp_id]
    rw [finProdFinEquiv.apply_symm_apply]
  have hinv_hom : inv ≫ hom =
      𝟙 ((∐ fun _ : Fin A.len => (𝟙_ C : C)) ⊗ (∐ fun _ : Fin B.len => (𝟙_ C : C))) := by
    apply curry_injective
    apply Sigma.hom_ext
    intro j
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry]
    have h1 : ((∐ fun _ : Fin A.len => (𝟙_ C : C)) ◁
          Sigma.ι (fun _ : Fin B.len => (𝟙_ C : C)) j) ≫ inv ≫ hom =
        (ρ_ (∐ fun _ : Fin A.len => (𝟙_ C : C))).hom ≫
          Sigma.desc (fun i : Fin A.len =>
            Sigma.ι (fun _ : Fin (A ⊗ B).len => (𝟙_ C : C)) (finProdFinEquiv (i, j))) ≫ hom := by
      rw [← Category.assoc]
      dsimp only [inv]
      rw [← uncurry_natural_left, Sigma.ι_desc, uncurry_curry, Category.assoc]
    rw [h1, Category.comp_id]
    rw [← cancel_epi (ρ_ (∐ fun _ : Fin A.len => (𝟙_ C : C))).inv, Iso.inv_hom_id_assoc]
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_desc_assoc]
    apply CartesianMonoidalCategory.hom_ext
    · dsimp only [hom]
      rw [Category.assoc, lift_fst]
      let ij : Fin (A ⊗ B).len := finProdFinEquiv (i, j)
      have hL : Sigma.ι (fun _ : Fin (A ⊗ B).len => (𝟙_ C : C)) ij ≫
          fA = Sigma.ι (fun _ : Fin A.len => (𝟙_ C : C)) i := by
        dsimp only [fA, canonFunctor]
        rw [Sigma.ι_desc]
        change Sigma.ι (fun _ : Fin A.len => (𝟙_ C : C)) (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1 = _
        rw [finProdFinEquiv.symm_apply_apply]
      change Sigma.ι (fun _ : Fin (A ⊗ B).len => (𝟙_ C : C)) ij ≫ fA = _
      rw [hL, Category.assoc, Category.assoc ((ρ_ _).inv), whiskerLeft_fst, ← Category.assoc]
      have hrho : (ρ_ (∐ fun _ : Fin A.len => (𝟙_ C : C))).inv ≫
          fst (∐ fun _ : Fin A.len => (𝟙_ C : C)) (𝟙_ C) = 𝟙 _ := by
        rw [fst_def, toUnit_unique (isTerminalTensorUnit.from (𝟙_ C)) (𝟙 (𝟙_ C)),
          whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]
      rw [Category.assoc, hrho, Category.comp_id]
    · dsimp only [hom]
      rw [Category.assoc, lift_snd]
      let ij : Fin (A ⊗ B).len := finProdFinEquiv (i, j)
      have hL : Sigma.ι (fun _ : Fin (A ⊗ B).len => (𝟙_ C : C)) ij ≫
          fB = Sigma.ι (fun _ : Fin B.len => (𝟙_ C : C)) j := by
        dsimp only [fB, canonFunctor]
        rw [Sigma.ι_desc]
        change Sigma.ι (fun _ : Fin B.len => (𝟙_ C : C)) (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = _
        rw [finProdFinEquiv.symm_apply_apply]
      change Sigma.ι (fun _ : Fin (A ⊗ B).len => (𝟙_ C : C)) ij ≫ fB = _
      rw [hL, Category.assoc, Category.assoc ((ρ_ _).inv), whiskerLeft_snd]
      rw [← Category.assoc, ← Category.assoc]
      rw [toUnit_unique ((Sigma.ι _ i ≫ (ρ_ _).inv) ≫ snd _ _) (𝟙 (𝟙_ C)), Category.id_comp]
  have hGcone : IsLimit ((canonFunctor C).mapCone c.cone) := IsLimit.mk
    (fun s => lift (s.π.app ⟨WalkingPair.left⟩) (s.π.app ⟨WalkingPair.right⟩) ≫ inv)
    (fun s ⟨j⟩ => by
      cases j
      · let pL : s.pt ⟶ (∐ fun _ : Fin A.len => (𝟙_ C : C)) := s.π.app ⟨WalkingPair.left⟩
        let pR : s.pt ⟶ (∐ fun _ : Fin B.len => (𝟙_ C : C)) := s.π.app ⟨WalkingPair.right⟩
        change (lift pL pR ≫ inv) ≫ fA = pL
        rw [Category.assoc]
        have hfst : inv ≫ fA = fst _ _ := by
          rw [← lift_fst fA fB]
          change inv ≫ hom ≫ fst _ _ = _
          rw [← Category.assoc, hinv_hom, Category.id_comp]
        rw [hfst, lift_fst]
      · let pL : s.pt ⟶ (∐ fun _ : Fin A.len => (𝟙_ C : C)) := s.π.app ⟨WalkingPair.left⟩
        let pR : s.pt ⟶ (∐ fun _ : Fin B.len => (𝟙_ C : C)) := s.π.app ⟨WalkingPair.right⟩
        change (lift pL pR ≫ inv) ≫ fB = pR
        rw [Category.assoc]
        have hsnd : inv ≫ fB = snd _ _ := by
          rw [← lift_snd fA fB]
          change inv ≫ hom ≫ snd _ _ = _
          rw [← Category.assoc, hinv_hom, Category.id_comp]
        rw [hsnd, lift_snd])
    (fun s m hm => by
      let m' : s.pt ⟶ (∐ fun _ : Fin (A ⊗ B).len => (𝟙_ C : C)) := m
      let pL : s.pt ⟶ (∐ fun _ : Fin A.len => (𝟙_ C : C)) := s.π.app ⟨WalkingPair.left⟩
      let pR : s.pt ⟶ (∐ fun _ : Fin B.len => (𝟙_ C : C)) := s.π.app ⟨WalkingPair.right⟩
      have hm1 : m' ≫ fA = pL := hm ⟨WalkingPair.left⟩
      have hm2 : m' ≫ fB = pR := hm ⟨WalkingPair.right⟩
      have hmh : m' ≫ hom = lift pL pR := by
        apply CartesianMonoidalCategory.hom_ext
        · dsimp only [hom]; rw [Category.assoc, lift_fst, lift_fst]; exact hm1
        · dsimp only [hom]; rw [Category.assoc, lift_snd, lift_snd]; exact hm2
      change m' = lift pL pR ≫ inv
      rw [← hmh, Category.assoc, hhom_inv, Category.comp_id])
  have : PreservesLimit (pair A B) (canonFunctor C) :=
    preservesLimit_of_preserves_limit_cone c.isLimit hGcone
  exact preservesLimit_of_iso_diagram (canonFunctor C) (diagramIsoPair K).symm

private lemma canonFunctor_isBCCC [MonoidalClosed C] : IsBCCCFunctor (canonFunctor C) := by
  have : PreservesFiniteCoproducts (canonFunctor C) :=
    canonFunctor_preservesFiniteCoproducts C
  have : PreservesLimitsOfShape (Discrete PEmpty.{1}) (canonFunctor C) :=
    canonFunctor_preservesTerminal C
  have : PreservesLimitsOfShape (Discrete WalkingPair) (canonFunctor C) :=
    canonFunctor_preservesBinaryProducts C
  have : HasFiniteProducts S := hasFiniteProducts_of_has_binary_and_terminal
  have : PreservesFiniteProducts (canonFunctor C) :=
    PreservesFiniteProducts.of_preserves_binary_and_terminal (canonFunctor C)
  exact ⟨inferInstance, inferInstance, monoidalClosedFunctor_of_skeleton (canonFunctor C)⟩

private def ptInj (X : S) (i : Fin X.len) : FintypeCat.Skeleton.mk 1 ⟶ X :=
  mkHom (fun _ => i)

private def ptCofan (X : S) : Cofan (fun _ : Fin X.len => (FintypeCat.Skeleton.mk 1 : S)) :=
  Cofan.mk X (ptInj X)

private def ptCofanIsColimit (X : S) : IsColimit (ptCofan X) :=
  Cofan.IsColimit.mk (ptCofan X)
    (fun t => mkHom (fun i => (t.inj i ⟨(0 : Fin 1)⟩).down))
    (fun t i => hom_ext_S (fun z => by
      change (t.inj i ⟨(0 : Fin 1)⟩).down = (t.inj i ⟨z⟩).down
      rw [Fin.eq_zero (z : Fin 1)]))
    (fun t h hh => hom_ext_S (fun i =>
      congrArg (fun φ : FintypeCat.Skeleton.mk 1 ⟶ _ => (φ ⟨(0 : Fin 1)⟩).down) (hh i)))

private lemma canonFunctor_unique [MonoidalClosed C] (H : S ⥤ C) (hH : IsBCCCFunctor H) :
    Nonempty (H ≅ canonFunctor C) := by
  have := hH.preservesFiniteProducts
  have := hH.preservesFiniteCoproducts
  let e1 : H.obj (FintypeCat.Skeleton.mk 1) ≅ 𝟙_ C :=
    (isTerminalMkOne.isTerminalObj H _).uniqueUpToIso isTerminalTensorUnit
  let cG : ∀ X : S,
      Cocone (Discrete.functor (fun _ : Fin X.len => (FintypeCat.Skeleton.mk 1 : S)) ⋙ H) :=
    fun X =>
      { pt := ∐ (fun _ : Fin X.len => (𝟙_ C : C))
        ι :=
          { app := fun ⟨i⟩ => e1.hom ≫ Sigma.ι (fun _ : Fin X.len => (𝟙_ C : C)) i
            naturality := by
              intro ⟨i⟩ ⟨j⟩ h
              have hij : i = j := Discrete.eq_of_hom h
              subst hij
              simp } }
  let hcG : ∀ X : S, IsColimit (cG X) := fun X => IsColimit.mk
    (fun t => Sigma.desc (fun i : Fin X.len => e1.inv ≫ t.ι.app ⟨i⟩))
    (fun t ⟨i⟩ => by
      change (e1.hom ≫ Sigma.ι (fun _ : Fin X.len => (𝟙_ C : C)) i) ≫ _ = _
      rw [Category.assoc, Sigma.ι_desc, Iso.hom_inv_id_assoc])
    (fun t h hh => by
      dsimp only [cG] at h ⊢
      apply Sigma.hom_ext
      intro i
      have hi : (e1.hom ≫ Sigma.ι (fun _ : Fin X.len => (𝟙_ C : C)) i) ≫ h = t.ι.app ⟨i⟩ :=
        hh ⟨i⟩
      rw [Category.assoc] at hi
      rw [Sigma.ι_desc, ← hi, Iso.inv_hom_id_assoc])
  let isoObj : ∀ X : S, H.obj X ≅ (canonFunctor C).obj X := fun X =>
    (isColimitOfPreserves H (ptCofanIsColimit X)).coconePointUniqueUpToIso (hcG X)
  have hiso_fac : ∀ (X : S) (i : Fin X.len),
      H.map (ptInj X i) ≫ (isoObj X).hom =
        e1.hom ≫ Sigma.ι (fun _ : Fin X.len => (𝟙_ C : C)) i := fun X i =>
    IsColimit.comp_coconePointUniqueUpToIso_hom
      (isColimitOfPreserves H (ptCofanIsColimit X)) (hcG X) ⟨i⟩
  refine ⟨NatIso.ofComponents isoObj (fun {X Y} f => ?_)⟩
  apply (isColimitOfPreserves H (ptCofanIsColimit X)).hom_ext
  intro ⟨i⟩
  have hpt : ptInj X i ≫ f = ptInj Y (f ⟨i⟩).down := hom_ext_S (fun _ => rfl)
  change H.map (ptInj X i) ≫ (H.map f ≫ (isoObj Y).hom) =
    H.map (ptInj X i) ≫ ((isoObj X).hom ≫ (canonFunctor C).map f)
  have hL : H.map (ptInj X i) ≫ (H.map f ≫ (isoObj Y).hom) =
      e1.hom ≫ Sigma.ι (fun _ : Fin Y.len => (𝟙_ C : C)) (f ⟨i⟩).down := by
    rw [← Category.assoc, ← H.map_comp, hpt, hiso_fac Y]
  have hR : H.map (ptInj X i) ≫ ((isoObj X).hom ≫ (canonFunctor C).map f) =
      e1.hom ≫ Sigma.ι (fun _ : Fin Y.len => (𝟙_ C : C)) (f ⟨i⟩).down := by
    rw [← Category.assoc, hiso_fac X i]
    change (e1.hom ≫ Sigma.ι (fun _ : Fin X.len => (𝟙_ C : C)) i) ≫
      Sigma.desc (fun j : Fin X.len => Sigma.ι (fun _ : Fin Y.len => (𝟙_ C : C)) (f ⟨j⟩).down) = _
    rw [Category.assoc, Sigma.ι_desc]
  exact hL.trans hR.symm

end CanonicalFunctor

private lemma isBiinitial_S : IsBiinitialBCCC S := by
  intro C _ _ _ _
  refine ⟨⟨canonFunctor C, canonFunctor_isBCCC C⟩, fun F₁ F₂ h₁ h₂ => ?_⟩
  rcases canonFunctor_unique C F₁ h₁ with ⟨e₁⟩
  rcases canonFunctor_unique C F₂ h₂ with ⟨e₂⟩
  exact ⟨e₁.trans e₂.symm⟩

private def toSet : S ⥤ Type :=
  FintypeCat.Skeleton.incl.{0} ⋙ FintypeCat.incl.{0}

private lemma toSet_isBCCC : IsBCCCFunctor toSet := by
  have : PreservesFiniteLimits toSet := comp_preservesFiniteLimits _ _
  have : PreservesFiniteColimits toSet := comp_preservesFiniteColimits _ _
  have : PreservesFiniteProducts toSet := inferInstance
  have : PreservesFiniteCoproducts toSet := inferInstance
  exact ⟨inferInstance, inferInstance, monoidalClosedFunctor_of_skeleton toSet⟩

end OMA.Mo457246

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_457246.main := by
  constructor
  · exact ⟨OMA.Mo457246.S, inferInstance, inferInstance, inferInstance, inferInstance,
      OMA.Mo457246.isBiinitial_S⟩
  · intro B _ _ _ _ hB
    rcases (hB OMA.Mo457246.S).1 with ⟨F₀, hF₀⟩
    let G := OMA.Mo457246.canonFunctor B
    have hG : OMA.S_mo_457246.IsBCCCFunctor G := OMA.Mo457246.canonFunctor_isBCCC B
    have hGF : OMA.S_mo_457246.IsBCCCFunctor (G ⋙ F₀) :=
      OMA.Mo457246.isBCCCFunctor_comp hG hF₀
    have hFG : OMA.S_mo_457246.IsBCCCFunctor (F₀ ⋙ G) :=
      OMA.Mo457246.isBCCCFunctor_comp hF₀ hG
    rcases (OMA.Mo457246.isBiinitial_S OMA.Mo457246.S).2 (G ⋙ F₀) (𝟭 _)
      hGF (OMA.Mo457246.isBCCCFunctor_id OMA.Mo457246.S) with ⟨ε⟩
    rcases (hB B).2 (𝟭 B) (F₀ ⋙ G)
      (OMA.Mo457246.isBCCCFunctor_id B) hFG with ⟨η⟩
    let e : B ≌ OMA.Mo457246.S := CategoryTheory.Equivalence.mk F₀ G η ε
    have : F₀.IsEquivalence := e.isEquivalence_functor
    have : OMA.Mo457246.toSet.Full := inferInstanceAs
      (FintypeCat.Skeleton.incl.{0} ⋙ FintypeCat.incl.{0}).Full
    have : OMA.Mo457246.toSet.Faithful := inferInstanceAs
      (FintypeCat.Skeleton.incl.{0} ⋙ FintypeCat.incl.{0}).Faithful
    exact ⟨F₀ ⋙ OMA.Mo457246.toSet,
      OMA.Mo457246.isBCCCFunctor_comp hF₀ OMA.Mo457246.toSet_isBCCC,
      inferInstance, inferInstance⟩
