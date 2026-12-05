import OMAStatements.S_mo_415557

open CategoryTheory
open scoped Classical

universe u v w v' w'

namespace OMA.Mo415557

private def Gaunt (C : Type v) [Category.{w} C] : Prop :=
  ∀ {X Y : C} (e : X ≅ Y), ∃ h : X = Y, e.hom = eqToHom h

private lemma gaunt_of_faithful {C : Type v} {D : Type v'} [Category.{w} C]
    [Category.{w'} D] (F : C ⥤ D) [F.Faithful] (hinj : Function.Injective F.obj)
    (hD : Gaunt D) : Gaunt C := by
  intro X Y e
  obtain ⟨h, he⟩ := hD (F.mapIso e)
  have hXY := hinj h
  subst Y
  exact ⟨rfl, F.map_injective (by simpa using he)⟩

private lemma functor_eq_of_iso {C : Type v} {D : Type v'} [Category.{w} C]
    [Category.{w'} D] (hD : Gaunt D) {F G : C ⥤ D} (e : F ≅ G) : F = G := by
  choose hobj hmap using fun X => hD (e.app X)
  exact Functor.ext_of_iso e hobj hmap

private structure Splitting {C : Type v} [Category.{w} C] {X : C} (p : X ⟶ X) where
  obj : C
  inclusion : obj ⟶ X
  projection : X ⟶ obj
  retract : inclusion ≫ projection = 𝟙 obj
  factor : projection ≫ inclusion = p

private noncomputable def chooseSplitting {C : Type v} [Category.{w} C]
    [IsIdempotentComplete C] {X : C} {p : X ⟶ X} (hp : p ≫ p = p) : Splitting p :=
  (show Nonempty (Splitting p) from by
    obtain ⟨Y, i, e, hi, he⟩ := IsIdempotentComplete.idempotents_split X p hp
    exact ⟨⟨Y, i, e, hi, he⟩⟩).some

private def Splitting.map {C : Type v} {D : Type v'} [Category.{w} C] [Category.{w'} D]
    {X : C} {p : X ⟶ X} (s : Splitting p) (F : C ⥤ D) : Splitting (F.map p) where
  obj := F.obj s.obj
  inclusion := F.map s.inclusion
  projection := F.map s.projection
  retract := by rw [← F.map_comp, s.retract, F.map_id]
  factor := by rw [← F.map_comp, s.factor]

private lemma splitting_unique {D : Type v} [Category.{w} D] (hD : Gaunt D)
    {X : D} {p : X ⟶ X} (s t : Splitting p) : s = t := by
  have fixedP (a : Splitting p) : p ≫ a.projection = a.projection := by
    calc
      p ≫ a.projection = (a.projection ≫ a.inclusion) ≫ a.projection :=
        congrArg (· ≫ a.projection) a.factor.symm
      _ = a.projection := by rw [Category.assoc, a.retract, Category.comp_id]
  let e : s.obj ≅ t.obj :=
    ⟨s.inclusion ≫ t.projection, t.inclusion ≫ s.projection,
      by simp [Category.assoc, ← Category.assoc t.projection, t.factor, fixedP, s.retract],
      by simp [Category.assoc, ← Category.assoc s.projection, s.factor, fixedP, t.retract]⟩
  obtain ⟨h, he⟩ := hD e
  rcases s with ⟨S, i, r, hir, hri⟩
  rcases t with ⟨T, j, q, hjq, hqj⟩
  change S = T at h
  subst T
  change i ≫ q = 𝟙 S at he
  have hij : i = j := by
    calc
      i = i ≫ p := by rw [← hri, ← Category.assoc, hir, Category.id_comp]
      _ = (i ≫ q) ≫ j := by rw [Category.assoc, hqj]
      _ = j := by rw [he, Category.id_comp]
  have hrq : r = q := by
    calc
      r = r ≫ (i ≫ q) := by rw [he, Category.comp_id]
      _ = p ≫ q := by rw [← Category.assoc, hri]
      _ = q := by rw [← hqj, Category.assoc, hjq, Category.comp_id]
  cases hij
  cases hrq
  rfl

-- An edge records an arrow together with both of its objects.
private structure Edge (C : Type v) [Category.{w} C] where
  source : C
  target : C
  hom : source ⟶ target

private def edge {C : Type v} [Category.{w} C] {X Y : C} (f : X ⟶ Y) : Edge C :=
  ⟨X, Y, f⟩

private lemma edge_injective {C : Type v} [Category.{w} C] {X Y : C} :
    Function.Injective (edge (X := X) (Y := Y)) := by
  intro f g h
  injection h

private def Edge.map {C : Type v} {D : Type v'} [Category.{w} C] [Category.{w'} D]
    (F : C ⥤ D) (a : Edge C) : Edge D :=
  edge (F.map a.hom)

private lemma split_edge_congr {D : Type v} [Category.{w} D] (hD : Gaunt D)
    {X Y : D} {p : X ⟶ X} {q : Y ⟶ Y} (h : edge p = edge q)
    (s : Splitting p) (t : Splitting q) :
    edge s.inclusion = edge t.inclusion ∧ edge s.projection = edge t.projection := by
  have ho : X = Y := congrArg Edge.source h
  subst Y
  have hp := edge_injective h
  subst q
  cases splitting_unique hD s t
  exact ⟨rfl, rfl⟩

private noncomputable def composeEdges {D : Type v} [Category.{w} D]
    (a b : Edge D) : Edge D :=
  if h : a.target = b.source then edge (a.hom ≫ eqToHom h ≫ b.hom) else a

private lemma composeEdges_edge {D : Type v} [Category.{w} D] {X Y Z : D}
    (f : X ⟶ Y) (g : Y ⟶ Z) : composeEdges (edge f) (edge g) = edge (f ≫ g) := by
  unfold composeEdges
  rw [dif_pos (show (edge f).target = (edge g).source from rfl)]
  change edge (f ≫ eqToHom (rfl : Y = Y) ≫ g) = _
  simp

private noncomputable def splitEndomorphism {D : Type v} [Category.{w} D]
    [IsIdempotentComplete D] {X : D} (p : X ⟶ X) (fallback : Edge D) : Edge D × Edge D :=
  if hp : p ≫ p = p then
    let s := chooseSplitting hp
    (edge s.inclusion, edge s.projection)
  else (fallback, fallback)

private noncomputable def splitEdges {D : Type v} [Category.{w} D] [IsIdempotentComplete D]
    (a : Edge D) : Edge D × Edge D :=
  if h : a.target = a.source then splitEndomorphism (a.hom ≫ eqToHom h) a
  else (a, a)

private lemma splitEdges_edge {D : Type v} [Category.{w} D] [IsIdempotentComplete D]
    {X : D} {p : X ⟶ X} (hp : p ≫ p = p) :
    splitEdges (edge p) =
      (edge (chooseSplitting hp).inclusion, edge (chooseSplitting hp).projection) := by
  unfold splitEdges
  rw [dif_pos (show (edge p).target = (edge p).source from rfl)]
  change splitEndomorphism (p ≫ eqToHom (rfl : X = X)) (edge p) = _
  rw [eqToHom_refl, Category.comp_id]
  exact dif_pos hp

section Generated

variable {C : Type v} {A : Type v'} [Category.{v} C] [Category.{w'} A]
variable [IsIdempotentComplete A] (η : C ⥤ A)

-- Close the image under identities, composition, and the two arrows of each splitting.
private inductive Generated : Edge A → Prop
  | image (a : Edge C) : Generated (a.map η)
  | source {a : Edge A} : Generated a → Generated (edge (𝟙 a.source))
  | target {a : Edge A} : Generated a → Generated (edge (𝟙 a.target))
  | comp {X Y Z : A} {f : X ⟶ Y} {g : Y ⟶ Z} :
      Generated (edge f) → Generated (edge g) → Generated (edge (f ≫ g))
  | inclusion {X : A} {p : X ⟶ X} (hp : p ≫ p = p) :
      Generated (edge p) → Generated (edge (chooseSplitting hp).inclusion)
  | projection {X : A} {p : X ⟶ X} (hp : p ≫ p = p) :
      Generated (edge p) → Generated (edge (chooseSplitting hp).projection)

private inductive Code (C : Type v) [Category.{v} C] : Type v
  | image : Edge C → Code C
  | source : Code C → Code C
  | target : Code C → Code C
  | comp : Code C → Code C → Code C
  | inclusion : Code C → Code C
  | projection : Code C → Code C

private noncomputable def evaluate : Code C → Edge A
  | .image a => a.map η
  | .source t => edge (𝟙 (evaluate t).source)
  | .target t => edge (𝟙 (evaluate t).target)
  | .comp t s => composeEdges (evaluate t) (evaluate s)
  | .inclusion t => (splitEdges (evaluate t)).1
  | .projection t => (splitEdges (evaluate t)).2

private lemma exists_code {a : Edge A} (ha : Generated η a) :
    ∃ t, evaluate η t = a := by
  induction ha with
  | image a => exact ⟨.image a, rfl⟩
  | source _ ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨.source t, by
      rw [evaluate]
      exact congrArg (fun a => edge (𝟙 a.source)) ht⟩
  | target _ ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨.target t, by
      rw [evaluate]
      exact congrArg (fun a => edge (𝟙 a.target)) ht⟩
  | comp _ _ ihf ihg =>
    obtain ⟨t, ht⟩ := ihf
    obtain ⟨s, hs⟩ := ihg
    exact ⟨.comp t s, by simp only [evaluate, ht, hs, composeEdges_edge]⟩
  | inclusion hp _ ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨.inclusion t, by simp only [evaluate, ht, splitEdges_edge hp]⟩
  | projection hp _ ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨.projection t, by simp only [evaluate, ht, splitEdges_edge hp]⟩

private def GeneratedCategory := {X : A // Generated η (edge (𝟙 X))}

private instance : Category.{w'} (GeneratedCategory η) where
  Hom X Y := {f : X.val ⟶ Y.val // Generated η (edge f)}
  id X := ⟨𝟙 X.val, X.property⟩
  comp f g := ⟨f.val ≫ g.val, .comp f.property g.property⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

private def inclusion : GeneratedCategory η ⥤ A where
  obj X := X.val
  map f := f.val

private instance : (inclusion η).Faithful where
  map_injective h := Subtype.val_injective h

private def image : C ⥤ GeneratedCategory η where
  obj X := ⟨η.obj X, by simpa [Edge.map, edge] using (Generated.image (η := η) (edge (𝟙 X)))⟩
  map f := ⟨η.map f, .image (edge f)⟩
  map_id X := Subtype.ext (η.map_id X)
  map_comp f g := Subtype.ext (η.map_comp f g)

private instance : Small.{v} (GeneratedCategory η) :=
  small_of_injective_of_exists (evaluate η)
    (g := fun X : GeneratedCategory η => edge (𝟙 X.val))
    (fun _X _Y h => Subtype.ext (congrArg Edge.source h))
    (fun X => exists_code η X.property)

private instance locallySmallGenerated : LocallySmall.{v} (GeneratedCategory η) where
  hom_small _X _Y :=
    small_of_injective_of_exists (evaluate η) (g := fun f : _X ⟶ _Y => edge f.val)
      (fun _f _g h => Subtype.ext (edge_injective h)) (fun f => exists_code η f.property)

private noncomputable def generatedSplitting {X : GeneratedCategory η} {p : X ⟶ X}
    (hp : p.val ≫ p.val = p.val) : Splitting p :=
  let s := chooseSplitting hp
  have hi : Generated η (edge s.inclusion) := .inclusion hp p.property
  have he : Generated η (edge s.projection) := .projection hp p.property
  ⟨⟨s.obj, hi.source⟩, ⟨s.inclusion, hi⟩, ⟨s.projection, he⟩,
    Subtype.ext s.retract, Subtype.ext s.factor⟩

private instance : IsIdempotentComplete (GeneratedCategory η) where
  idempotents_split _X _p hp :=
    let s := generatedSplitting η (congrArg Subtype.val hp)
    ⟨s.obj, s.inclusion, s.projection, s.retract, s.factor⟩

private def liftEdge {a : Edge A} (ha : Generated η a) : Edge (GeneratedCategory η) :=
  edge (X := ⟨a.source, ha.source⟩) (Y := ⟨a.target, ha.target⟩) ⟨a.hom, ha⟩

variable {D : Type v} [Category.{v} D]

private def mappedEdge (F : GeneratedCategory η ⥤ D) {a : Edge A} (ha : Generated η a) :
    Edge D :=
  (liftEdge η ha).map F

private lemma mappedEdge_source (F : GeneratedCategory η ⥤ D) {a : Edge A}
    (ha : Generated η a) :
    mappedEdge η F ha.source = edge (𝟙 (mappedEdge η F ha).source) := by
  change edge (F.map (𝟙 _)) = _
  rw [F.map_id]
  rfl

private lemma mappedEdge_target (F : GeneratedCategory η ⥤ D) {a : Edge A}
    (ha : Generated η a) :
    mappedEdge η F ha.target = edge (𝟙 (mappedEdge η F ha).target) := by
  change edge (F.map (𝟙 _)) = _
  rw [F.map_id]
  rfl

private lemma mappedEdge_comp (F : GeneratedCategory η ⥤ D) {X Y Z : A}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : Generated η (edge f)) (hg : Generated η (edge g)) :
    mappedEdge η F (hf.comp hg) =
      composeEdges (mappedEdge η F hf) (mappedEdge η F hg) := by
  let X' : GeneratedCategory η := ⟨X, hf.source⟩
  let Y' : GeneratedCategory η := ⟨Y, hf.target⟩
  let Z' : GeneratedCategory η := ⟨Z, hg.target⟩
  let f' : X' ⟶ Y' := ⟨f, hf⟩
  let g' : Y' ⟶ Z' := ⟨g, hg⟩
  change edge (F.map (f' ≫ g')) = _
  rw [F.map_comp]
  exact (composeEdges_edge _ _).symm

private lemma edge_heq {X Y X' Y' : D} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (h : edge f = edge g) : HEq f g := by
  have hx : X = X' := congrArg Edge.source h
  have hy : Y = Y' := congrArg Edge.target h
  subst X' Y'
  exact heq_of_eq (edge_injective h)

private lemma agree_on_generated (hD : Gaunt D) {F G : GeneratedCategory η ⥤ D}
    (h : image η ⋙ F = image η ⋙ G) {a : Edge A} (ha : Generated η a) :
    mappedEdge η F ha = mappedEdge η G ha := by
  induction ha with
  | image a =>
    change a.map (image η ⋙ F) = a.map (image η ⋙ G)
    rw [h]
  | source ha ih =>
    rw [mappedEdge_source, mappedEdge_source]
    exact congrArg (fun a => edge (𝟙 a.source)) ih
  | target ha ih =>
    rw [mappedEdge_target, mappedEdge_target]
    exact congrArg (fun a => edge (𝟙 a.target)) ih
  | comp hf hg ihf ihg =>
    rw [mappedEdge_comp η F hf hg, mappedEdge_comp η G hf hg, ihf, ihg]
  | inclusion hp ha ih =>
    exact (split_edge_congr hD ih
      ((generatedSplitting η hp).map F) ((generatedSplitting η hp).map G)).1
  | projection hp ha ih =>
    exact (split_edge_congr hD ih
      ((generatedSplitting η hp).map F) ((generatedSplitting η hp).map G)).2

private lemma precomp_image_injective (hD : Gaunt D) :
    Function.Injective (fun F : GeneratedCategory η ⥤ D => image η ⋙ F) := by
  intro F G h
  apply Functor.hext
  · intro X
    exact congrArg Edge.source (agree_on_generated η hD h X.property)
  · intro X Y f
    exact edge_heq (agree_on_generated η hD h f.property)

end Generated

section Product

variable {I : Type v} (D : I → Type v') [∀ i, Category.{w'} (D i)]

private lemma gaunt_product (hD : ∀ i, Gaunt (D i)) : Gaunt ((i : I) → D i) := by
  intro X Y e
  have ho : X = Y := funext fun i => (hD i ((Pi.eval D i).mapIso e)).choose
  subst Y
  refine ⟨rfl, funext fun i => ?_⟩
  exact (hD i ((Pi.eval D i).mapIso e)).choose_spec

private lemma idempotentComplete_product (hD : ∀ i, IsIdempotentComplete (D i)) :
    IsIdempotentComplete ((i : I) → D i) := by
  refine ⟨fun X p hp => ?_⟩
  let s (i : I) : Splitting (p i) :=
    letI := hD i
    chooseSplitting (congrFun hp i)
  exact ⟨fun i => (s i).obj, fun i => (s i).inclusion, fun i => (s i).projection,
    funext fun i => (s i).retract, funext fun i => (s i).factor⟩

end Product

private def Local : ObjectProperty Cat.{u, u} :=
  fun D => Gaunt D ∧ IsIdempotentComplete D

private structure Test (C : Cat.{u, u}) where
  target : Cat.{u, u}
  isLocal : Local target
  functor : C ⥤ target

private abbrev TestProduct (C : Cat.{u, u}) := (t : Test C) → t.target

private instance testProductComplete (C : Cat.{u, u}) : IsIdempotentComplete (TestProduct C) :=
  idempotentComplete_product (fun t : Test C => t.target) (fun t => t.isLocal.2)

private def evaluateAll (C : Cat.{u, u}) : C ⥤ TestProduct C :=
  Functor.pi' fun t => t.functor

private abbrev Closure (C : Cat.{u, u}) := GeneratedCategory (evaluateAll C)

private lemma gaunt_closure (C : Cat.{u, u}) : Gaunt (Closure C) :=
  gaunt_of_faithful (inclusion (evaluateAll C)) Subtype.val_injective
    (gaunt_product (fun t : Test C => t.target) (fun t => t.isLocal.1))

private instance smallClosureHoms (C : Cat.{u, u}) : Small.{u} (ShrinkHoms (Closure C)) :=
  inferInstanceAs (Small.{u} (Closure C))

private abbrev Reflection (C : Cat.{u, u}) := Shrink.{u} (ShrinkHoms (Closure C))

private noncomputable def shrinkClosure (C : Cat.{u, u}) : Closure C ≌ Reflection C :=
  (ShrinkHoms.equivalence.{u} (Closure C)).trans (Shrink.equivalence.{u} _)

private lemma reflection_local (C : Cat.{u, u}) : Local (Cat.of (Reflection C)) :=
  ⟨gaunt_of_faithful (shrinkClosure C).inverse (equivShrink _).symm.injective (gaunt_closure C),
    Idempotents.Equivalence.isIdempotentComplete (shrinkClosure C) inferInstance⟩

private noncomputable def reflectionUnit (C : Cat.{u, u}) : C ⥤ Reflection C :=
  image (evaluateAll C) ⋙ (shrinkClosure C).functor

private lemma reflection_bijective (C D : Cat.{u, u}) (hD : Local D) :
    Function.Bijective (fun F : Reflection C ⥤ D => reflectionUnit C ⋙ F) := by
  let E := shrinkClosure C
  have he : E.functor ⋙ E.inverse = 𝟭 (Closure C) :=
    functor_eq_of_iso (gaunt_closure C) E.unitIso.symm
  have ei : E.inverse ⋙ E.functor = 𝟭 (Reflection C) :=
    functor_eq_of_iso (reflection_local C).1 E.counitIso
  constructor
  · intro F G h
    have h' : E.functor ⋙ F = E.functor ⋙ G :=
      precomp_image_injective (evaluateAll C) hD.1 h
    calc
      F = (E.inverse ⋙ E.functor) ⋙ F := by rw [ei, Functor.id_comp]
      _ = (E.inverse ⋙ E.functor) ⋙ G := congrArg (E.inverse ⋙ ·) h'
      _ = G := by rw [ei, Functor.id_comp]
  · intro F
    let proj := inclusion (evaluateAll C) ⋙ Pi.eval (fun t : Test C => t.target) ⟨D, hD, F⟩
    refine ⟨E.inverse ⋙ proj, ?_⟩
    change (image (evaluateAll C) ⋙ (E.functor ⋙ E.inverse)) ⋙ proj = F
    rw [he, Functor.comp_id]
    rfl

private noncomputable def reflectionObj (C : Cat.{u, u}) : Local.FullSubcategory :=
  ⟨Cat.of (Reflection C), reflection_local C⟩

private noncomputable def reflectionEquiv (C : Cat.{u, u}) (D : Local.FullSubcategory) :
    (reflectionObj C ⟶ D) ≃ (C ⟶ Local.ι.obj D) :=
  Equiv.ofBijective (fun (F : reflectionObj C ⟶ D) =>
    (reflectionUnit C).toCatHom ≫ Local.ι.map F) (by
    constructor
    · intro F G h
      apply ObjectProperty.hom_ext
      apply Cat.ext
      exact (reflection_bijective C D.obj D.property).1
        (congrArg Cat.Hom.toFunctor h)
    · intro F
      have hsurj : Function.Surjective (fun G : Reflection C ⥤ D.obj =>
          reflectionUnit C ⋙ G) := (reflection_bijective C D.obj D.property).2
      obtain ⟨G, hG⟩ := hsurj (Cat.Hom.toFunctor F)
      exact ⟨ObjectProperty.homMk G.toCatHom, Cat.ext hG⟩)

private lemma reflection_naturality (C : Cat.{u, u}) (D D' : Local.FullSubcategory)
    (g : D ⟶ D') (f : reflectionObj C ⟶ D) :
    reflectionEquiv C D' (f ≫ g) = reflectionEquiv C D f ≫ Local.ι.map g := by
  let η : C ⟶ Local.ι.obj (reflectionObj C) := (reflectionUnit C).toCatHom
  change η ≫ Local.ι.map (f ≫ g) = (η ≫ Local.ι.map f) ≫ Local.ι.map g
  rw [Functor.map_comp, Category.assoc]

private noncomputable def reflector : Cat.{u, u} ⥤ Local.FullSubcategory :=
  Adjunction.leftAdjointOfEquiv reflectionEquiv reflection_naturality

private noncomputable def reflectionAdjunction : reflector.{u} ⊣ Local.ι :=
  Adjunction.adjunctionOfEquivLeft reflectionEquiv reflection_naturality

private lemma adjunction_unit (C : Cat.{u, u}) :
    reflectionAdjunction.unit.app C = (reflectionUnit C).toCatHom := by
  change (reflectionUnit C).toCatHom ≫ 𝟙 (Cat.of (Reflection C)) = _
  exact Category.comp_id _

open CategoryTheory.Idempotents

-- The monoid {0, 1} gives a one-object category with a nonidentity idempotent.
private abbrev Example := ULift.{u} (SingleObj (ULift.{u} Bool))

private instance exampleCategory : Category.{u} Example.{u} :=
  uliftCategory (SingleObj (ULift.{u} Bool))

private def star : Example.{u} := ⟨SingleObj.star _⟩

private lemma example_eqToHom {X Y : Example.{u}} (h : X = Y) :
    eqToHom h = (1 : ULift.{u} Bool) := by
  subst Y
  rfl

private lemma bool_mul_self (a : ULift.{u} Bool) : a * a = a := by
  obtain ⟨a⟩ := a
  cases a <;> rfl

private lemma gaunt_karoubi_example : Gaunt (Karoubi Example.{u}) := by
  intro P Q e
  let f : ULift.{u} Bool := e.hom.f
  let g : ULift.{u} Bool := e.inv.f
  have hP := congrArg (fun f : P ⟶ P => f.f) e.hom_inv_id
  have hQ := congrArg (fun f : Q ⟶ Q => f.f) e.inv_hom_id
  change g * f = P.p at hP
  change f * g = Q.p at hQ
  have hpq : (P.p : ULift.{u} Bool) = Q.p := by
    rw [← hP, ← hQ, mul_comm]
  have hPQ : P = Q := by
    apply Karoubi.ext (Subsingleton.elim P.X Q.X)
    rw [example_eqToHom]
    let p : ULift.{u} Bool := P.p
    let q : ULift.{u} Bool := Q.p
    change 1 * p = q * 1
    rw [one_mul, mul_one]
    exact hpq
  subst Q
  refine ⟨rfl, Karoubi.hom_ext _ _ ?_⟩
  let p : ULift.{u} Bool := P.p
  change f = p
  have hfixed := Karoubi.p_comp e.hom
  change f * p = f at hfixed
  calc
    f = f * p := hfixed.symm
    _ = f * (g * f) := congrArg (f * ·) hP.symm
    _ = g * (f * f) := mul_left_comm _ _ _
    _ = p := by rw [bool_mul_self, hP]

private def zeroEnd : star.{u} ⟶ star.{u} := (0 : ULift.{u} Bool)

private def zeroObject : Karoubi Example.{u} :=
  ⟨star, zeroEnd, bool_mul_self _⟩

private def zeroSplitting : Splitting ((toKaroubi Example.{u}).map zeroEnd) :=
  ⟨zeroObject, zeroObject.decompId_i, zeroObject.decompId_p,
    zeroObject.decompId.symm, zeroObject.decomp_p.symm⟩

private lemma zeroObject_ne : zeroObject.{u} ≠ (toKaroubi Example.{u}).obj star := by
  intro h
  have hf := congrArg (fun P : Karoubi Example.{u} => (P.p : ULift.{u} Bool).down) h
  exact Bool.false_ne_true hf

private abbrev exampleCat : Cat.{u, u} := Cat.of Example.{u}

private lemma unit_not_surjective : ¬ Function.Surjective (reflectionUnit exampleCat.{u}).obj := by
  let K : Cat.{u, u} := Cat.of (Karoubi Example.{u})
  have hK : Local K := ⟨gaunt_karoubi_example, inferInstanceAs (IsIdempotentComplete (Karoubi _))⟩
  let η : Example.{u} ⥤ Reflection exampleCat.{u} := reflectionUnit exampleCat.{u}
  obtain ⟨F, hF⟩ := (reflection_bijective exampleCat.{u} K hK).2 (toKaroubi Example.{u})
  change η ⋙ F = toKaroubi Example.{u} at hF
  have hp₀ : zeroEnd ≫ zeroEnd = zeroEnd := bool_mul_self _
  have hp : η.map zeroEnd ≫ η.map zeroEnd = η.map zeroEnd :=
    (η.map_comp zeroEnd zeroEnd).symm.trans (congrArg (fun f => η.map f) hp₀)
  let s := @chooseSplitting _ _ (reflection_local exampleCat.{u}).2 _ _ hp
  have hEdge : edge (F.map (η.map zeroEnd)) = edge ((toKaroubi Example.{u}).map zeroEnd) :=
    congrArg (fun G : Example.{u} ⥤ Karoubi Example.{u} => (edge zeroEnd).map G) hF
  have hobj : F.obj s.obj = zeroObject :=
    congrArg Edge.source (split_edge_congr hK.1 hEdge (s.map F) zeroSplitting).1
  intro hsurj
  change Function.Surjective η.obj at hsurj
  obtain ⟨x, hx⟩ := hsurj s.obj
  have hx0 : x = star.{u} := Subsingleton.elim _ _
  refine zeroObject_ne (hobj.symm.trans ?_)
  exact (congrArg F.obj (hx.symm.trans (congrArg η.obj hx0))).trans (Functor.congr_obj hF star)

end OMA.Mo415557

theorem OMA.solution : type_of% @OMA.S_mo_415557.main := by
  open OMA.Mo415557 in
  refine ⟨Local, reflector, reflectionAdjunction, exampleCat, ⟨star⟩, ?_⟩
  rw [adjunction_unit]
  exact unit_not_surjective
