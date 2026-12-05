import OMAStatements.S_mo_282119
import Mathlib

/-!
Finite-limit-preserving functors `FintypeCat^op ⥤ C` are equivalent to `C` via evaluation at the
one-point set. Faithful and full: every finite set is the coproduct of its points, so a
finite-limit-preserving `F` sends it to a product of copies of `F(pt)`. Essentially surjective:
`S ↦ ∏_S X` preserves finite limits, since `Hom(T, ∏_S X)` is naturally `(T ⟶ X)^S`.
-/

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace OMA.P_mo_282119

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]

noncomputable def powF (X : C) : FintypeCat.{0}ᵒᵖ ⥤ C where
  obj S := ∏ᶜ (fun _ : S.unop => X)
  map {S T} f := Pi.lift (fun t : T.unop => Pi.π (fun _ : S.unop => X) (f.unop t))
  map_id := by intros; ext; simp
  map_comp := by intros; ext; simp

noncomputable def homEquiv (X T : C) (S : FintypeCat.{0}) :
    (T ⟶ ∏ᶜ (fun _ : S => X)) ≃ (ULift.{v} S ⟶ (T ⟶ X)) where
  toFun g := TypeCat.ofHom (fun s => g ≫ Pi.π _ s.down)
  invFun h := Pi.lift (fun s => h ⟨s⟩)
  left_inv g := by ext; simp
  right_inv h := by ext s; simp

lemma aux (X T : C) (S S' : FintypeCat.{0}) (f : S' ⟶ S) (g : T ⟶ ∏ᶜ fun _ : S => X) (s : S') :
    (g ≫ Pi.lift fun t => Pi.π (fun _ : S => X) (f t)) ≫ Pi.π (fun _ : S' => X) s =
      g ≫ Pi.π (fun _ : S => X) (f s) := by
  simp

noncomputable def homIso (X T : C) :
    powF X ⋙ coyoneda.obj (op T) ≅
      FintypeCat.incl.op ⋙ uliftFunctor.{v, 0}.op ⋙ yoneda.obj (T ⟶ X) :=
  NatIso.ofComponents (fun S => Equiv.toIso (homEquiv X T S.unop)) (by
    intro S S' f
    ext g
    refine ConcreteCategory.hom_ext _ _ (fun s => ?_)
    change (g ≫ (powF X).map f) ≫ Pi.π (fun _ : S'.unop => X) s.down =
      g ≫ Pi.π (fun _ : S.unop => X) (f.unop s.down)
    exact aux X T S.unop S'.unop f.unop g s.down)

lemma powF_preserves (X : C) : PreservesFiniteLimits (powF X) := by
  have : PreservesFiniteLimits (FintypeCat.incl.{0}.op) := preservesFiniteLimits_op _
  have : PreservesFiniteLimits (uliftFunctor.{v, 0}.op) := preservesFiniteLimits_op _
  constructor
  intro J _ _
  constructor
  intro K
  constructor
  intro c hc
  refine ⟨(Cone.isLimitCoyonedaEquiv _).symm (fun T => ?_)⟩
  have hG : IsLimit ((FintypeCat.incl.op ⋙ uliftFunctor.{v, 0}.op ⋙
      yoneda.obj (T.unop ⟶ X)).mapCone c) := isLimitOfPreserves _ hc
  exact IsLimit.mapConeEquiv (homIso X T.unop).symm hG

def pt : FintypeCat.{0} := FintypeCat.of PUnit.{1}

def pick (S : FintypeCat.{0}) (s : S) : pt ⟶ S := FintypeCat.homMk (fun _ => s)

def fanS (S : FintypeCat.{0}) : Fan (fun _ : S => (op pt : FintypeCat.{0}ᵒᵖ)) :=
  Fan.mk (op S) (fun s => (pick S s).op)

def fanS_isLimit (S : FintypeCat.{0}) : IsLimit (fanS S) :=
  Fan.IsLimit.mk _ (fun t => (FintypeCat.homMk (fun s => (t.proj s).unop PUnit.unit)).op)
    (by
      intro t j
      apply Quiver.Hom.unop_inj
      ext x
      cases x
      rfl)
    (by
      intro t m hm
      apply Quiver.Hom.unop_inj
      ext s
      have h := congrArg (fun (f : t.pt ⟶ op pt) => (Quiver.Hom.unop f : pt ⟶ unop t.pt) PUnit.unit) (hm s)
      exact h)

lemma ext_of_pres (F : FintypeCat.{0}ᵒᵖ ⥤ C) [PreservesFiniteLimits F] {S : FintypeCat.{0}} {A : C}
    (f g : A ⟶ F.obj (op S))
    (h : ∀ s : S, f ≫ F.map (pick S s).op = g ≫ F.map (pick S s).op) : f = g :=
  (isLimitOfPreserves F (fanS_isLimit S)).hom_ext (fun ⟨s⟩ => h s)

noncomputable def liftP (F : FintypeCat.{0}ᵒᵖ ⥤ C) [PreservesFiniteLimits F] {S : FintypeCat.{0}}
    {A : C} (f : ∀ s : S, A ⟶ F.obj (op pt)) : A ⟶ F.obj (op S) :=
  (isLimitOfPreserves F (fanS_isLimit S)).lift ⟨A, Discrete.natTrans (fun s => f s.as)⟩

lemma liftP_fac (F : FintypeCat.{0}ᵒᵖ ⥤ C) [PreservesFiniteLimits F] {S : FintypeCat.{0}}
    {A : C} (f : ∀ s : S, A ⟶ F.obj (op pt)) (s : S) :
    liftP F f ≫ F.map (pick S s).op = f s :=
  (isLimitOfPreserves F (fanS_isLimit S)).fac ⟨A, Discrete.natTrans (fun s => f s.as)⟩ ⟨s⟩

lemma pick_comp {S S' : FintypeCat.{0}} (g : S' ⟶ S) (s : S') : pick S' s ≫ g = pick S (g s) := by
  ext x
  rfl

lemma pick_pt (x : pt) : pick pt x = 𝟙 pt := by
  ext y
  cases x
  cases y
  rfl

abbrev PF (C : Type u) [Category.{v} C] : ObjectProperty (FintypeCat.{0}ᵒᵖ ⥤ C) :=
  fun F => PreservesFiniteLimits F

noncomputable def E : (PF C).FullSubcategory ⥤ C :=
  (PF C).ι ⋙ (evaluation _ C).obj (op pt)

lemma E_faithful : (E (C := C)).Faithful where
  map_injective {X Y} a b h := by
    haveI : PreservesFiniteLimits Y.obj := Y.property
    ext S
    apply ext_of_pres Y.obj
    intro s
    rw [← NatTrans.naturality, ← NatTrans.naturality]
    change _ ≫ a.hom.app (op pt) = _ ≫ b.hom.app (op pt)
    change a.hom.app (op pt) = b.hom.app (op pt) at h
    rw [h]

noncomputable def fullMap (X Y : (PF C).FullSubcategory)
    (f : X.obj.obj (op pt) ⟶ Y.obj.obj (op pt)) : X.obj ⟶ Y.obj :=
  haveI : PreservesFiniteLimits Y.obj := Y.property
  { app := fun S => liftP Y.obj (fun s => X.obj.map (pick S.unop s).op ≫ f)
    naturality := by
      intro S S' g
      apply ext_of_pres Y.obj
      intro s
      rw [Category.assoc, Category.assoc, liftP_fac, ← Functor.map_comp]
      have hg : g ≫ (pick S'.unop s).op = (pick S.unop (g.unop s)).op := by
        apply Quiver.Hom.unop_inj
        exact pick_comp g.unop s
      rw [hg, liftP_fac, ← Category.assoc, ← Functor.map_comp, hg] }

lemma E_full : (E (C := C)).Full where
  map_surjective {X Y} f := by
    haveI : PreservesFiniteLimits Y.obj := Y.property
    refine ⟨ObjectProperty.homMk (fullMap X Y f), ?_⟩
    change liftP Y.obj (fun s => X.obj.map (pick pt s).op ≫ f) = f
    apply ext_of_pres Y.obj
    intro s
    rw [liftP_fac, pick_pt]
    simp only [op_id]
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
      Category.comp_id]

lemma E_essSurj : (E (C := C)).EssSurj where
  mem_essImage X := by
    have : Unique (unop (op pt)).obj := inferInstanceAs (Unique PUnit.{1})
    exact ⟨⟨powF X, powF_preserves X⟩, ⟨productUniqueIso (fun _ : (unop (op pt)).obj => X)⟩⟩

end OMA.P_mo_282119

open OMA.P_mo_282119 in
theorem OMA.solution : type_of% @OMA.S_mo_282119.main := by
  intro C _ _
  have : (E (C := C)).IsEquivalence :=
    { faithful := E_faithful, full := E_full, essSurj := E_essSurj }
  exact ⟨(E (C := C)).asEquivalence⟩
