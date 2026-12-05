import OMAStatements.S_mo_444518
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

open CategoryTheory Bicategory OMA.S_mo_444518
open scoped CategoryTheory.Bicategory
open scoped CategoryTheory.Lax.LaxTrans
open scoped CategoryTheory.Lax.LaxTrans.LaxFunctor

namespace OMA.P_mo_444518

section Counterexample

inductive BoolSingleObj : Type
  | star
  deriving DecidableEq

instance : Subsingleton BoolSingleObj :=
  ⟨fun a b => by cases a; cases b; rfl⟩

private abbrev boolLe (a b : Bool) : Prop := a = true → b = true

private instance (a b : Bool) : Decidable (boolLe a b) := by
  unfold boolLe; infer_instance

private lemma boolLe_refl (a : Bool) : boolLe a a := fun h => h

private lemma boolLe_trans {a b c : Bool} (h₁ : boolLe a b) (h₂ : boolLe b c) :
    boolLe a c := fun h => h₂ (h₁ h)

private lemma boolLe_antisymm {a b : Bool} (h₁ : boolLe a b) (h₂ : boolLe b a) :
    a = b := by
  cases a <;> cases b <;> simp_all [boolLe]

instance : CategoryStruct BoolSingleObj where
  Hom _ _ := Bool
  id _ := false
  comp a b := a || b

instance (x y : BoolSingleObj) : Category (x ⟶ y) where
  Hom a b := PLift (boolLe a b)
  id _ := PLift.up (boolLe_refl _)
  comp h₁ h₂ := PLift.up (boolLe_trans h₁.down h₂.down)

instance {x y : BoolSingleObj} {a b : x ⟶ y} : Subsingleton (a ⟶ b) where
  allEq p q := by
    cases p; cases q; rfl

instance : Bicategory.{0, 0} BoolSingleObj where
  whiskerLeft := fun {a b c} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) => PLift.up (fun hx => by
    change (f || g) = true at hx
    change (f || h) = true
    cases f
    · exact η.down hx
    · simp)
  whiskerRight := fun {a b c} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) => PLift.up (fun hx => by
    change (f || h) = true at hx
    change (g || h) = true
    cases h
    · simpa using η.down (by simpa using hx)
    · simp)
  associator a b c := eqToIso (Bool.or_assoc a b c)
  leftUnitor a := eqToIso (Bool.false_or a)
  rightUnitor a := eqToIso (Bool.or_false a)
  whiskerLeft_id := by intros; exact Subsingleton.elim _ _
  whiskerLeft_comp := by intros; exact Subsingleton.elim _ _
  id_whiskerLeft := by intros; exact Subsingleton.elim _ _
  comp_whiskerLeft := by intros; exact Subsingleton.elim _ _
  id_whiskerRight := by intros; exact Subsingleton.elim _ _
  comp_whiskerRight := by intros; exact Subsingleton.elim _ _
  whiskerRight_id := by intros; exact Subsingleton.elim _ _
  whiskerRight_comp := by intros; exact Subsingleton.elim _ _
  whisker_assoc := by intros; exact Subsingleton.elim _ _
  whisker_exchange := by intros; exact Subsingleton.elim _ _
  pentagon := by intros; exact Subsingleton.elim _ _
  triangle := by intros; exact Subsingleton.elim _ _

instance : Bicategory.Strict BoolSingleObj where
  id_comp {_ _} f := Bool.false_or f
  comp_id {_ _} f := Bool.or_false f
  assoc {_ _ _ _} f g h := Bool.or_assoc f g h
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

lemma bool_or_le_false {a b : Bool} (h : boolLe (a || b) false) :
    a = false ∧ b = false := by
  cases a <;> cases b <;> simp_all [boolLe]

lemma boolSingleObj_hom₂_subsingleton {x y : BoolSingleObj} {a b : x ⟶ y} :
    Subsingleton (a ⟶ b) :=
  ⟨fun p q => by cases p; cases q; rfl⟩

lemma strictlyUnitary_ext {X Y : Type} [Bicategory.{0, 0} X] [Bicategory.{0, 0} Y]
    (hsub : ∀ {y₁ y₂ : Y} {u v : y₁ ⟶ y₂}, Subsingleton (u ⟶ v))
    {F G : StrictlyUnitaryLaxFunctor X Y}
    (hobj : ∀ x : X, F.obj x = G.obj x)
    (hmap : ∀ {x y : X} (f : x ⟶ y), HEq (F.map f) (G.map f)) : F = G := by
  cases F with | mk FtoLax _ _ =>
  cases G with | mk GtoLax _ _ =>
  congr 1
  cases FtoLax with | mk FtoP FmapId FmapComp _ _ _ _ _ =>
  cases GtoLax with | mk GtoP GmapId GmapComp _ _ _ _ _ =>
  cases FtoP with | mk FtoQ Fmap₂ _ =>
  cases GtoP with | mk GtoQ Gmap₂ _ =>
  cases FtoQ with | mk Fobj Fmap₂_p =>
  cases GtoQ with | mk Gobj Gmap₂_p =>
  cases Fobj with | mk Fobj_fn Fmap_fn =>
  cases Gobj with | mk Gobj_fn Gmap_fn =>
  dsimp only at hobj hmap
  have hobj' : Fobj_fn = Gobj_fn := funext hobj
  subst hobj'
  have hmap' : @Fmap_fn = @Gmap_fn := by
    funext x y f
    exact eq_of_heq (hmap f)
  subst hmap'
  have hmap₂' : @Fmap₂_p = @Gmap₂_p := by
    funext x y f g α; exact @Subsingleton.elim _ hsub _ _
  subst hmap₂'
  have hmap₂ : @Fmap₂ = @Gmap₂ := rfl
  have hmapId : @FmapId = @GmapId := by
    funext x; exact @Subsingleton.elim _ hsub _ _
  subst hmapId
  have hmapComp : @FmapComp = @GmapComp := by
    funext x y z f g; exact @Subsingleton.elim _ hsub _ _
  subst hmapComp
  rfl

lemma fun2_boolSingleObj_hom₂_subsingleton {X : Type} [Bicategory.{0, 0} X]
    {F G : Fun₂ X BoolSingleObj} {η θ : F ⟶ G} : Subsingleton (η ⟶ θ) :=
  ⟨fun m₁ m₂ => by
    apply InducedBicategory.Hom₂.ext
    ext x
    exact Subsingleton.elim _ _⟩

lemma fun2_boolSingleObj_hom_ext {X : Type} [Bicategory.{0, 0} X]
    {F G : Fun₂ X BoolSingleObj} {η θ : F ⟶ G}
    (happ : ∀ x : X, (η.hom.app x : Bool) = (θ.hom.app x : Bool)) : η = θ := by
  apply InducedBicategory.hom_ext
  rcases η with ⟨ηh⟩
  rcases θ with ⟨θh⟩
  dsimp only at happ ⊢
  rcases ηh with ⟨ηapp, ηnat, _, _, _⟩
  rcases θh with ⟨θapp, θnat, _, _, _⟩
  have happ' : ηapp = θapp := funext happ
  subst happ'
  congr 1
  funext x y f
  exact Subsingleton.elim _ _

lemma heq_fun2_boolSingleObj_hom {X : Type} [Bicategory.{0, 0} X]
    {F₁ F₂ G₁ G₂ : Fun₂ X BoolSingleObj}
    (hF : F₁ = F₂) (hG : G₁ = G₂) {f : F₁ ⟶ G₁} {g : F₂ ⟶ G₂}
    (h : ∀ x : X, (f.hom.app x : Bool) = (g.hom.app x : Bool)) : HEq f g := by
  subst hF; subst hG
  exact heq_of_eq (fun2_boolSingleObj_hom_ext h)

lemma fun2_boolSingleObj_skeletal {X : Type} [Bicategory.{0, 0} X]
    {F G : Fun₂ X BoolSingleObj} (e : F ≌ G) : F = G := by
  have heq : ∀ x : X, (e.hom.hom.app x : Bool) = false ∧ (e.inv.hom.app x : Bool) = false := by
    intro x
    have hle : boolLe ((e.hom.hom.app x : Bool) || (e.inv.hom.app x : Bool)) false :=
      (e.unit.inv.hom.as.app x).down
    exact bool_or_le_false hle
  apply strictlyUnitary_ext (fun {_ _ _ _} => boolSingleObj_hom₂_subsingleton)
    (fun x => Subsingleton.elim (F.obj x) (G.obj x))
  intro x y f
  have h1 : boolLe (G.map f) (F.map f) := by
    have hn : boolLe ((e.hom.hom.app x : Bool) || (G.map f : Bool))
        ((F.map f : Bool) || (e.hom.hom.app y : Bool)) :=
      (e.hom.hom.naturality f).down
    simpa [(heq x).1, (heq y).1] using hn
  have h2 : boolLe (F.map f) (G.map f) := by
    have hn : boolLe ((e.inv.hom.app x : Bool) || (F.map f : Bool))
        ((G.map f : Bool) || (e.inv.hom.app y : Bool)) :=
      (e.inv.hom.naturality f).down
    simpa [(heq x).2, (heq y).2] using hn
  exact heq_of_eq (boolLe_antisymm h2 h1)

lemma fun2_fun2_boolSingleObj_skeletal {B C : Type} [Bicategory.{0, 0} B] [Bicategory.{0, 0} C]
    {Φ₁ Φ₂ : Fun₂ B (Fun₂ C BoolSingleObj)} (e : Φ₁ ≌ Φ₂) : Φ₁ = Φ₂ := by
  have heq : ∀ (b : B) (c : C),
      ((e.hom.hom.app b).hom.app c : Bool) = false ∧
      ((e.inv.hom.app b).hom.app c : Bool) = false := by
    intro b c
    have hle : boolLe (((e.hom.hom.app b).hom.app c : Bool) ||
        ((e.inv.hom.app b).hom.app c : Bool)) false :=
      (e.unit.inv.hom.as.app b).hom.as.app c |>.down
    exact bool_or_le_false hle
  have hobj : ∀ b : B, Φ₁.obj b = Φ₂.obj b := fun b =>
    fun2_boolSingleObj_skeletal
      { hom := e.hom.hom.app b
        inv := e.inv.hom.app b
        unit := Iso.mk (InducedBicategory.Hom₂.mk (e.unit.hom.hom.as.app b).hom)
          (InducedBicategory.Hom₂.mk (e.unit.inv.hom.as.app b).hom)
          (@Subsingleton.elim _ fun2_boolSingleObj_hom₂_subsingleton _ _)
          (@Subsingleton.elim _ fun2_boolSingleObj_hom₂_subsingleton _ _)
        counit := Iso.mk (InducedBicategory.Hom₂.mk (e.counit.hom.hom.as.app b).hom)
          (InducedBicategory.Hom₂.mk (e.counit.inv.hom.as.app b).hom)
          (@Subsingleton.elim _ fun2_boolSingleObj_hom₂_subsingleton _ _)
          (@Subsingleton.elim _ fun2_boolSingleObj_hom₂_subsingleton _ _) }
  apply strictlyUnitary_ext (fun {_ _ _ _} => fun2_boolSingleObj_hom₂_subsingleton) hobj
  intro b₁ b₂ f
  apply heq_fun2_boolSingleObj_hom (hobj b₁) (hobj b₂)
  intro c
  have h1 : boolLe ((Φ₂.map f).hom.app c : Bool) ((Φ₁.map f).hom.app c : Bool) := by
    have hn := ((e.hom.hom.naturality f).hom.as.app c).down
    change boolLe (((e.hom.hom.app b₁).hom.app c : Bool) || ((Φ₂.map f).hom.app c : Bool))
      (((Φ₁.map f).hom.app c : Bool) || ((e.hom.hom.app b₂).hom.app c : Bool)) at hn
    simpa [(heq b₁ c).1, (heq b₂ c).1] using hn
  have h2 : boolLe ((Φ₁.map f).hom.app c : Bool) ((Φ₂.map f).hom.app c : Bool) := by
    have hn := ((e.inv.hom.naturality f).hom.as.app c).down
    change boolLe (((e.inv.hom.app b₁).hom.app c : Bool) || ((Φ₁.map f).hom.app c : Bool))
      (((Φ₂.map f).hom.app c : Bool) || ((e.inv.hom.app b₂).hom.app c : Bool)) at hn
    simpa [(heq b₁ c).2, (heq b₂ c).2] using hn
  exact boolLe_antisymm h2 h1

inductive Two : Type
  | two0
  | two1
  deriving DecidableEq

private def TwoHom : Two → Two → Type
  | .two0, .two0 => Unit
  | .two0, .two1 => Unit
  | .two1, .two0 => Empty
  | .two1, .two1 => Unit

instance : Category Two where
  Hom := TwoHom
  id x := by cases x <;> exact ()
  comp {x y z} f g := by
    cases x <;> cases y <;> cases z
    · exact ()
    · exact ()
    · exact ()
    · exact ()
    · exact Empty.elim f
    · exact Empty.elim f
    · exact Empty.elim g
    · exact ()
  id_comp {x y} f := by cases x <;> cases y <;> cases f <;> rfl
  comp_id {x y} f := by cases x <;> cases y <;> cases f <;> rfl
  assoc {w x y z} f g h := by
    cases w <;> cases x <;> cases y <;> cases z <;> cases f <;> cases g <;> cases h <;> rfl

abbrev I : Type := LocallyDiscrete Two

private def f01 : (LocallyDiscrete.mk Two.two0 : I) ⟶ LocallyDiscrete.mk Two.two1 := ⟨()⟩

private abbrev Key1 : Type :=
  { t : Bool × Bool × Bool × Bool // boolLe (t.2.2.1 || t.2.1) (t.1 || t.2.2.2) }

private def mkFun2I (x : Bool) : Fun₂ I BoolSingleObj :=
  StrictlyUnitaryLaxFunctor.mk'
    { obj := fun _ => BoolSingleObj.star
      map := fun {a b} _ =>
        match a.as, b.as with
        | Two.two0, Two.two1 => x
        | _, _ => false
      map₂ := fun {_ _ f g} α => eqToHom (by
        have h := LocallyDiscrete.eq_of_hom α
        subst h; rfl)
      map_id := fun a => by cases a.as <;> rfl
      mapComp := fun {a b c} f g => PLift.up (by
        rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
        rcases f with ⟨f⟩; rcases g with ⟨g⟩
        cases a <;> cases b <;> cases c
        all_goals first | exact Empty.elim f | exact Empty.elim g | cases x <;> decide)
      mapComp_naturality_left := by intros; exact Subsingleton.elim _ _
      mapComp_naturality_right := by intros; exact Subsingleton.elim _ _
      map₂_associator := by intros; exact Subsingleton.elim _ _
      map₂_leftUnitor := by intros; exact Subsingleton.elim _ _
      map₂_rightUnitor := by intros; exact Subsingleton.elim _ _ }

private def mkTransI {x y p q : Bool} (hpq : boolLe (p || y) (x || q)) :
    mkFun2I x ⟶ mkFun2I y :=
  InducedBicategory.mkHom
    { app := fun a => match a.as with | Two.two0 => p | Two.two1 => q
      naturality := fun {a b} f => PLift.up (by
        rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases f with ⟨f⟩
        cases a <;> cases b
        · cases f; dsimp [CategoryStruct.comp, mkFun2I, StrictlyUnitaryLaxFunctor.mk', boolLe]
          cases p <;> simp
        · exact hpq
        · exact Empty.elim f
        · cases f; dsimp [CategoryStruct.comp, mkFun2I, StrictlyUnitaryLaxFunctor.mk', boolLe]
          cases q <;> simp)
      naturality_naturality := by intros; exact Subsingleton.elim _ _
      naturality_id := by intros; exact Subsingleton.elim _ _
      naturality_comp := by intros; exact Subsingleton.elim _ _ }

private def mkPhi1Obj (t : Key1) : Two → Fun₂ I BoolSingleObj
  | Two.two0 => mkFun2I t.1.1
  | Two.two1 => mkFun2I t.1.2.1

private def mkPhi1Map (t : Key1) : {a b : Two} → (a ⟶ b) → (mkPhi1Obj t a ⟶ mkPhi1Obj t b)
  | .two0, .two0, _ => 𝟙 _
  | .two0, .two1, _ => mkTransI t.2
  | .two1, .two0, f => Empty.elim f
  | .two1, .two1, _ => 𝟙 _

private def mkPhi1 (t : Key1) : Fun₂ I (Fun₂ I BoolSingleObj) :=
  StrictlyUnitaryLaxFunctor.mk'
    { obj := fun a => mkPhi1Obj t a.as
      map := fun {a b} f => mkPhi1Map t f.as
      map₂ := fun {_ _ f g} α => eqToHom (by
        have h := LocallyDiscrete.eq_of_hom α
        subst h; rfl)
      map_id := fun a => by rcases a with ⟨a⟩; cases a <;> rfl
      mapComp := fun {a b c} f g =>
        InducedBicategory.Hom₂.mk
          { as :=
              { app := fun u => PLift.up (by
                  rcases t with ⟨⟨x, y, p, q⟩, ht⟩
                  rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
                  rcases f with ⟨f⟩; rcases g with ⟨g⟩
                  cases a <;> cases b <;> cases c
                  all_goals first
                    | exact Empty.elim f
                    | exact Empty.elim g
                    | (cases f; cases g; rcases u with ⟨u⟩; cases u <;>
                        cases x <;> cases y <;> cases p <;> cases q <;>
                        exact id)) } }
      mapComp_naturality_left := by
        intros; exact @Subsingleton.elim _ fun2_boolSingleObj_hom₂_subsingleton _ _
      mapComp_naturality_right := by
        intros; exact @Subsingleton.elim _ fun2_boolSingleObj_hom₂_subsingleton _ _
      map₂_associator := by
        intros; exact @Subsingleton.elim _ fun2_boolSingleObj_hom₂_subsingleton _ _
      map₂_leftUnitor := by
        intros; exact @Subsingleton.elim _ fun2_boolSingleObj_hom₂_subsingleton _ _
      map₂_rightUnitor := by
        intros; exact @Subsingleton.elim _ fun2_boolSingleObj_hom₂_subsingleton _ _ }

private def toKey1 (Φ : Fun₂ I (Fun₂ I BoolSingleObj)) : Key1 :=
  ⟨((Φ.obj (LocallyDiscrete.mk Two.two0)).map f01,
    (Φ.obj (LocallyDiscrete.mk Two.two1)).map f01,
    ((Φ.map f01).hom.app (LocallyDiscrete.mk Two.two0) : Bool),
    ((Φ.map f01).hom.app (LocallyDiscrete.mk Two.two1) : Bool)),
    ((Φ.map f01).hom.naturality f01).down⟩

private def equivKey1 : Fun₂ I (Fun₂ I BoolSingleObj) ≃ Key1 where
  toFun := toKey1
  invFun := mkPhi1
  left_inv Φ := by
    have hobj : ∀ a : I, (mkPhi1 (toKey1 Φ)).obj a = Φ.obj a := by
      intro a
      rcases a with ⟨a⟩
      cases a
      · apply strictlyUnitary_ext (fun {_ _ _ _} => boolSingleObj_hom₂_subsingleton)
          (fun _ => Subsingleton.elim _ _)
        intro u v g
        rcases u with ⟨u⟩; rcases v with ⟨v⟩; rcases g with ⟨g⟩
        cases u <;> cases v
        · cases g
          have h1 : ((mkPhi1 (toKey1 Φ)).obj (LocallyDiscrete.mk Two.two0)).map
              (𝟙 (LocallyDiscrete.mk Two.two0)) = 𝟙 _ := ((mkPhi1 (toKey1 Φ)).obj _).map_id _
          have h2 : (Φ.obj (LocallyDiscrete.mk Two.two0)).map
              (𝟙 (LocallyDiscrete.mk Two.two0)) = 𝟙 _ := (Φ.obj _).map_id _
          exact heq_of_eq (h1.trans h2.symm)
        · cases g; apply heq_of_eq; rfl
        · exact Empty.elim g
        · cases g
          have h1 : ((mkPhi1 (toKey1 Φ)).obj (LocallyDiscrete.mk Two.two0)).map
              (𝟙 (LocallyDiscrete.mk Two.two1)) = 𝟙 _ := ((mkPhi1 (toKey1 Φ)).obj _).map_id _
          have h2 : (Φ.obj (LocallyDiscrete.mk Two.two0)).map
              (𝟙 (LocallyDiscrete.mk Two.two1)) = 𝟙 _ := (Φ.obj _).map_id _
          exact heq_of_eq (h1.trans h2.symm)
      · apply strictlyUnitary_ext (fun {_ _ _ _} => boolSingleObj_hom₂_subsingleton)
          (fun _ => Subsingleton.elim _ _)
        intro u v g
        rcases u with ⟨u⟩; rcases v with ⟨v⟩; rcases g with ⟨g⟩
        cases u <;> cases v
        · cases g
          have h1 : ((mkPhi1 (toKey1 Φ)).obj (LocallyDiscrete.mk Two.two1)).map
              (𝟙 (LocallyDiscrete.mk Two.two0)) = 𝟙 _ := ((mkPhi1 (toKey1 Φ)).obj _).map_id _
          have h2 : (Φ.obj (LocallyDiscrete.mk Two.two1)).map
              (𝟙 (LocallyDiscrete.mk Two.two0)) = 𝟙 _ := (Φ.obj _).map_id _
          exact heq_of_eq (h1.trans h2.symm)
        · cases g; apply heq_of_eq; rfl
        · exact Empty.elim g
        · cases g
          have h1 : ((mkPhi1 (toKey1 Φ)).obj (LocallyDiscrete.mk Two.two1)).map
              (𝟙 (LocallyDiscrete.mk Two.two1)) = 𝟙 _ := ((mkPhi1 (toKey1 Φ)).obj _).map_id _
          have h2 : (Φ.obj (LocallyDiscrete.mk Two.two1)).map
              (𝟙 (LocallyDiscrete.mk Two.two1)) = 𝟙 _ := (Φ.obj _).map_id _
          exact heq_of_eq (h1.trans h2.symm)
    apply strictlyUnitary_ext (fun {_ _ _ _} => fun2_boolSingleObj_hom₂_subsingleton) hobj
    intro a b f
    apply heq_fun2_boolSingleObj_hom (hobj a) (hobj b)
    intro u
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases f with ⟨f⟩
    cases a <;> cases b
    · cases f
      change (((mkPhi1 (toKey1 Φ)).map (𝟙 (LocallyDiscrete.mk Two.two0))).hom.app u : Bool) =
        ((Φ.map (𝟙 (LocallyDiscrete.mk Two.two0))).hom.app u : Bool)
      rw [(mkPhi1 (toKey1 Φ)).map_id, Φ.map_id]
      rfl
    · cases f
      rcases u with ⟨u⟩; cases u <;> rfl
    · exact Empty.elim f
    · cases f
      change (((mkPhi1 (toKey1 Φ)).map (𝟙 (LocallyDiscrete.mk Two.two1))).hom.app u : Bool) =
        ((Φ.map (𝟙 (LocallyDiscrete.mk Two.two1))).hom.app u : Bool)
      rw [(mkPhi1 (toKey1 Φ)).map_id, Φ.map_id]
      rfl
  right_inv t := by
    rcases t with ⟨⟨x, y, p, q⟩, ht⟩
    apply Subtype.ext
    dsimp [toKey1, mkPhi1, mkPhi1Obj, mkPhi1Map, mkTransI, mkFun2I,
      StrictlyUnitaryLaxFunctor.mk', f01]

private abbrev Key2 : Type :=
  { t : Bool × Bool × Bool × Bool × Bool //
    boolLe (t.1 || t.2.2.1) t.2.2.2.2 ∧ boolLe (t.2.1 || t.2.2.2.1) t.2.2.2.2 }

private def prodHom01L : ((LocallyDiscrete.mk Two.two0, LocallyDiscrete.mk Two.two0) : I × I) ⟶
    (LocallyDiscrete.mk Two.two0, LocallyDiscrete.mk Two.two1) := (𝟙 _, f01)
private def prodHom01R : ((LocallyDiscrete.mk Two.two0, LocallyDiscrete.mk Two.two0) : I × I) ⟶
    (LocallyDiscrete.mk Two.two1, LocallyDiscrete.mk Two.two0) := (f01, 𝟙 _)
private def prodHom10L : ((LocallyDiscrete.mk Two.two0, LocallyDiscrete.mk Two.two1) : I × I) ⟶
    (LocallyDiscrete.mk Two.two1, LocallyDiscrete.mk Two.two1) := (f01, 𝟙 _)
private def prodHom10R : ((LocallyDiscrete.mk Two.two1, LocallyDiscrete.mk Two.two0) : I × I) ⟶
    (LocallyDiscrete.mk Two.two1, LocallyDiscrete.mk Two.two1) := (𝟙 _, f01)
private def prodHom11 : ((LocallyDiscrete.mk Two.two0, LocallyDiscrete.mk Two.two0) : I × I) ⟶
    (LocallyDiscrete.mk Two.two1, LocallyDiscrete.mk Two.two1) := (f01, f01)

private def mkProdFunMap (t : Key2) (p q : I × I) : Bool :=
  match p.1.as, p.2.as, q.1.as, q.2.as with
  | Two.two0, Two.two0, Two.two0, Two.two1 => t.1.1
  | Two.two0, Two.two0, Two.two1, Two.two0 => t.1.2.1
  | Two.two0, Two.two1, Two.two1, Two.two1 => t.1.2.2.1
  | Two.two1, Two.two0, Two.two1, Two.two1 => t.1.2.2.2.1
  | Two.two0, Two.two0, Two.two1, Two.two1 => t.1.2.2.2.2
  | _, _, _, _ => false

private def mkProdFun (t : Key2) : Fun₂ (I × I) BoolSingleObj :=
  StrictlyUnitaryLaxFunctor.mk'
    { obj := fun _ => BoolSingleObj.star
      map := fun {p q} _ => mkProdFunMap t p q
      map₂ := fun {_ _ f g} α => eqToHom (by
        have h₁ := LocallyDiscrete.eq_of_hom α.1
        have h₂ := LocallyDiscrete.eq_of_hom α.2
        have h : f = g := Prod.ext h₁ h₂
        subst h; rfl)
      map_id := fun p => by
        rcases p with ⟨⟨a⟩, ⟨b⟩⟩
        cases a <;> cases b <;> rfl
      mapComp := fun {p q r} f g => PLift.up (by
        rcases p with ⟨⟨a₁⟩, ⟨b₁⟩⟩
        rcases q with ⟨⟨a₂⟩, ⟨b₂⟩⟩
        rcases r with ⟨⟨a₃⟩, ⟨b₃⟩⟩
        rcases f with ⟨⟨f₁⟩, ⟨f₂⟩⟩
        rcases g with ⟨⟨g₁⟩, ⟨g₂⟩⟩
        rcases t with ⟨⟨a, b, c, d, e⟩, hac, hbd⟩
        cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> cases a₃ <;> cases b₃
        all_goals first
          | exact Empty.elim f₁
          | exact Empty.elim f₂
          | exact Empty.elim g₁
          | exact Empty.elim g₂
          | exact hac
          | exact hbd
          | (dsimp [CategoryStruct.comp, mkProdFunMap, boolLe];
             simp [Bool.or_false, Bool.false_or]))
      mapComp_naturality_left := by intros; exact Subsingleton.elim _ _
      mapComp_naturality_right := by intros; exact Subsingleton.elim _ _
      map₂_associator := by intros; exact Subsingleton.elim _ _
      map₂_leftUnitor := by intros; exact Subsingleton.elim _ _
      map₂_rightUnitor := by intros; exact Subsingleton.elim _ _ }

private def toKey2 (G : Fun₂ (I × I) BoolSingleObj) : Key2 :=
  ⟨(G.map prodHom01L, G.map prodHom01R, G.map prodHom10L, G.map prodHom10R, G.map prodHom11),
    (G.mapComp prodHom01L prodHom10L).down,
    (G.mapComp prodHom01R prodHom10R).down⟩

private def equivKey2 : Fun₂ (I × I) BoolSingleObj ≃ Key2 where
  toFun := toKey2
  invFun := mkProdFun
  left_inv G := by
    apply strictlyUnitary_ext (fun {_ _ _ _} => boolSingleObj_hom₂_subsingleton)
      (fun _ => Subsingleton.elim _ _)
    intro p q f
    rcases p with ⟨⟨a₁⟩, ⟨b₁⟩⟩
    rcases q with ⟨⟨a₂⟩, ⟨b₂⟩⟩
    rcases f with ⟨⟨f₁⟩, ⟨f₂⟩⟩
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂
    all_goals first
      | exact Empty.elim f₁
      | exact Empty.elim f₂
      | (cases f₁; cases f₂; exact heq_of_eq (G.map_id _).symm)
      | (cases f₁; cases f₂; rfl)
  right_inv t := by
    rcases t with ⟨⟨a, b, c, d, e⟩, hac, hbd⟩
    apply Subtype.ext
    dsimp [toKey2, mkProdFun, mkProdFunMap, StrictlyUnitaryLaxFunctor.mk',
      prodHom01L, prodHom01R, prodHom10L, prodHom10R, prodHom11, f01]

lemma card_key1 : Fintype.card Key1 = 13 := by decide

lemma card_key2 : Fintype.card Key2 = 17 := by decide

lemma not_esurj_I :
    ¬ ∃ (f : Fun₂ I (Fun₂ I BoolSingleObj) → Fun₂ (I × I) BoolSingleObj),
      ∀ y : Fun₂ (I × I) BoolSingleObj, ∃ x : Fun₂ I (Fun₂ I BoolSingleObj), Nonempty (f x ≌ y) := by
  rintro ⟨f, hf⟩
  have hsurj : Function.Surjective (fun k : Key1 => equivKey2 (f (equivKey1.symm k))) := by
    intro k2
    obtain ⟨x, ⟨hx⟩⟩ := hf (equivKey2.symm k2)
    refine ⟨equivKey1 x, ?_⟩
    have hfx : f x = equivKey2.symm k2 := fun2_boolSingleObj_skeletal hx
    simp [hfx]
  have hle : Fintype.card Key2 ≤ Fintype.card Key1 :=
    Fintype.card_le_of_surjective _ hsurj
  rw [card_key1, card_key2] at hle
  omega

end Counterexample

end OMA.P_mo_444518

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444518.main) := by
  intro h
  obtain ⟨Ψ, _, hΨ⟩ := h OMA.P_mo_444518.I OMA.P_mo_444518.I OMA.P_mo_444518.BoolSingleObj
  exact OMA.P_mo_444518.not_esurj_I ⟨Ψ.obj, hΨ.1⟩
