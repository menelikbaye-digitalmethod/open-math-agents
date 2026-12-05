-- Credit: @zhibuzhibu
import OMAStatements.S_mo_514816

open CategoryTheory CategoryTheory.Limits

namespace OMA.Work

universe v

structure Chaos (A : Type v) where
  val : A

instance (A : Type v) : Category.{v} (Chaos A) where
  Hom _ _ := PUnit.{v + 1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

instance (A : Type v) (a b : Chaos A) : Subsingleton (a ⟶ b) :=
  inferInstanceAs (Subsingleton PUnit)

def chaosFunctor {C : Type v} [Category.{v} C] {A : Type v}
    (f : C → Chaos A) : C ⥤ Chaos A where
  obj := f
  map _ := PUnit.unit

section Pull

variable {A : Type v} {E : Cat.{v, v}} (F : E ⟶ Cat.of (Chaos A))

structure Pull (P : Over (Cat.of (Chaos A))) where
  x : P.left
  y : E
  w : P.hom.toFunctor.obj x = F.toFunctor.obj y

theorem Pull.ext {P : Over (Cat.of (Chaos A))} {p q : Pull F P}
    (hx : p.x = q.x) (hy : p.y = q.y) : p = q := by
  cases p; cases q; cases hx; cases hy; rfl

instance (P : Over (Cat.of (Chaos A))) : Category.{v} (Pull F P) where
  Hom p q := (p.x ⟶ q.x) × (p.y ⟶ q.y)
  id p := (𝟙 p.x, 𝟙 p.y)
  comp f g := (f.1 ≫ g.1, f.2 ≫ g.2)
  id_comp f := by apply Prod.ext <;> simp
  comp_id f := by apply Prod.ext <;> simp
  assoc f g h := by apply Prod.ext <;> simp [Category.assoc]

def pullSnd (P : Over (Cat.of (Chaos A))) : Cat.of (Pull F P) ⟶ E :=
  ({ obj := Pull.y
     map := fun f => f.2 } : Pull F P ⥤ E).toCatHom

def pullFst (P : Over (Cat.of (Chaos A))) : Cat.of (Pull F P) ⟶ P.left :=
  ({ obj := Pull.x
     map := fun f => f.1 } : Pull F P ⥤ P.left).toCatHom

def pullFunctor : Over (Cat.of (Chaos A)) ⥤ Over E where
  obj P := Over.mk (pullSnd F P)
  map {P Q} f := Over.homMk
    (({ obj := fun p => ⟨f.left.toFunctor.obj p.x, p.y,
          (Functor.congr_obj (congrArg Cat.Hom.toFunctor (Over.w f)) p.x).trans p.w⟩
        map := fun g => (f.left.toFunctor.map g.1, g.2)
        map_id := by intro p; exact Prod.ext (f.left.toFunctor.map_id p.x) rfl
        map_comp := by intros; exact Prod.ext (f.left.toFunctor.map_comp _ _) rfl } :
        Pull F P ⥤ Pull F Q).toCatHom)
      (by rfl)

def mapPullAdj : Over.map F ⊣ pullFunctor F := Adjunction.mkOfUnitCounit
  { unit :=
      { app := fun T => Over.homMk
          (({ obj := fun t => ⟨t, T.hom.toFunctor.obj t, rfl⟩
              map := fun f => (f, T.hom.toFunctor.map f)
              map_id := by intro t; exact Prod.ext rfl (T.hom.toFunctor.map_id t)
              map_comp := by intros; exact Prod.ext rfl (T.hom.toFunctor.map_comp _ _) } :
              T.left ⥤ Pull F ((Over.map F).obj T)).toCatHom) (by rfl)
        naturality := by
          intro X Y f
          have hf := congrArg Cat.Hom.toFunctor (Over.w f)
          apply Over.OverMorphism.ext
          apply Cat.Hom.ext
          apply CategoryTheory.Functor.hext
          · intro t
            apply Pull.ext
            · rfl
            · exact CategoryTheory.Functor.congr_obj hf t
          · intro t u g
            change HEq (f.left.toFunctor.map g, Y.hom.toFunctor.map (f.left.toFunctor.map g))
              (f.left.toFunctor.map g, X.hom.toFunctor.map g)
            have hh := CategoryTheory.Functor.hcongr_hom hf g
            dsimp at hh
            congr 1
            exact congrArg₂ (fun a b : E => a ⟶ b)
              (CategoryTheory.Functor.congr_obj hf t)
              (CategoryTheory.Functor.congr_obj hf u) }
    counit :=
      { app := fun P => Over.homMk (pullFst F P) (by
          apply Cat.Hom.ext
          exact CategoryTheory.Functor.ext (fun p => p.w)
            (fun _ _ _ => by change (_ : PUnit) = _; exact Subsingleton.elim _ _))
        naturality := by intros; rfl }
    left_triangle := by ext T; rfl
    right_triangle := by ext P; rfl }

theorem pullFunctor_isLeftAdjoint (h : OMA.S_mo_514816.IsExponentiableFunctor F) :
    (pullFunctor F).IsLeftAdjoint := by
  letI : (Over.pullback F).IsLeftAdjoint := h
  exact Functor.isLeftAdjoint_of_iso
    (Adjunction.rightAdjointUniq (Over.mapPullbackAdj F) (mapPullAdj F))

end Pull

abbrev PointType := Discrete PUnit.{v + 1}
abbrev EdgeType := ULift.{v} Bool
abbrev TagType := Discrete (ULift.{v} Bool)

def point {A : Type v} (a : Chaos A) : Over (Cat.of (Chaos A)) :=
  Over.mk (chaosFunctor (fun _ : PointType.{v} => a)).toCatHom

def edge {A : Type v} (a b : Chaos A) : Over (Cat.of (Chaos A)) :=
  Over.mk (chaosFunctor (fun t : EdgeType.{v} => if t.down then b else a)).toCatHom

def pointMap {A : Type v} (P : Over (Cat.of (Chaos A))) (p : P.left) :
    point (P.hom.toFunctor.obj p) ⟶ P :=
  Over.homMk (((CategoryTheory.Functor.const PointType.{v}).obj p).toCatHom) (by
    apply Cat.Hom.ext
    exact CategoryTheory.Functor.ext (fun _ => rfl)
      (fun _ _ _ => by change (_ : PUnit) = _; exact Subsingleton.elim _ _))

def tagged (E : Cat.{v, v}) : Over E :=
  Over.mk (CategoryTheory.Prod.fst E TagType.{v}).toCatHom

def tagMap {A : Type v} {E : Cat.{v, v}} (F : E ⟶ Cat.of (Chaos A))
    (P : Over (Cat.of (Chaos A))) (b : Bool) :
    (pullFunctor F).obj P ⟶ tagged E :=
  Over.homMk
    (({ obj := fun p => (p.y, Discrete.mk (ULift.up b))
        map := fun g => (g.2, 𝟙 _)
        map_id := by intro; rfl
        map_comp := by intros; apply Prod.ext; rfl; simp } :
        Pull F P ⥤ E × TagType.{v}).toCatHom) (by rfl)

theorem tag_naturality {A : Type v} {E : Cat.{v, v}} (F : E ⟶ Cat.of (Chaos A))
    {P Q : Over (Cat.of (Chaos A))} (f : P ⟶ Q) (b : Bool) :
    (pullFunctor F).map f ≫ tagMap F Q b = tagMap F P b := by
  rfl

theorem exp_surjective {A : Type v} {E : Cat.{v, v}}
    (F : E ⟶ Cat.of (Chaos A)) (hF : OMA.S_mo_514816.IsExponentiableFunctor F)
    (e : E) : Function.Surjective F.toFunctor.obj := by
  change Function.Surjective (F.toFunctor.obj : E → Chaos A)
  intro b
  by_contra hb
  have hb' : ∀ e : E, F.toFunctor.obj e ≠ b := by simpa using hb
  letI : (pullFunctor F).IsLeftAdjoint := pullFunctor_isLeftAdjoint F hF
  let adj := Adjunction.ofIsLeftAdjoint (pullFunctor F)
  let R := (pullFunctor F).rightAdjoint
  let T := tagged E
  let a : Chaos A := F.toFunctor.obj e
  let P : Over (Cat.of (Chaos A)) := edge a b
  let Q : Over (Cat.of (Chaos A)) := edge b a
  let u : P ⟶ R.obj T := adj.homEquiv P T (tagMap F P false)
  let w : Q ⟶ R.obj T := adj.homEquiv Q T (tagMap F Q true)
  let i : point b ⟶ P := pointMap P (ULift.up true)
  let j : point b ⟶ Q := pointMap Q (ULift.up false)
  have he : tagMap F (point b) false = tagMap F (point b) true := by
    apply Over.OverMorphism.ext
    apply Cat.Hom.ext
    exact CategoryTheory.Functor.ext
      (fun p => (hb' p.y p.w.symm).elim)
      (fun p _ _ => (hb' p.y p.w.symm).elim)
  have hij : i ≫ u = j ≫ w := by
    calc
      i ≫ u = adj.homEquiv (point b) T (tagMap F (point b) false) := by
        have hn := adj.homEquiv_naturality_left i (tagMap F P false)
        change adj.homEquiv (point b) T
          ((pullFunctor F).map i ≫ tagMap F P false) = i ≫ u at hn
        rw [tag_naturality F i false] at hn
        exact hn.symm
      _ = adj.homEquiv (point b) T (tagMap F (point b) true) := by rw [he]
      _ = j ≫ w := by
        have hn := adj.homEquiv_naturality_left j (tagMap F Q true)
        change adj.homEquiv (point b) T
          ((pullFunctor F).map j ≫ tagMap F Q true) = j ≫ w at hn
        rw [tag_naturality F j true] at hn
        exact hn
  have hmid : u.left.toFunctor.obj (ULift.up true) =
      w.left.toFunctor.obj (ULift.up false) :=
    CategoryTheory.Functor.congr_obj (congrArg Cat.Hom.toFunctor
      (congrArg Over.Hom.left hij)) (Discrete.mk PUnit.unit)
  let r₀ := u.left.toFunctor.obj (ULift.up false)
  let r₁ := w.left.toFunctor.obj (ULift.up true)
  let step : (ULift.up false : EdgeType.{v}) ⟶ ULift.up true := homOfLE (by decide)
  let f : r₀ ⟶ r₁ := u.left.toFunctor.map step ≫ eqToHom hmid ≫ w.left.toFunctor.map step
  have hr₀ : (R.obj T).hom.toFunctor.obj r₀ = a :=
    CategoryTheory.Functor.congr_obj (congrArg Cat.Hom.toFunctor (Over.w u)) (ULift.up false)
  have hr₁ : (R.obj T).hom.toFunctor.obj r₁ = a :=
    CategoryTheory.Functor.congr_obj (congrArg Cat.Hom.toFunctor (Over.w w)) (ULift.up true)
  let p₀ : Pull F (R.obj T) := ⟨r₀, e, hr₀⟩
  let p₁ : Pull F (R.obj T) := ⟨r₁, e, hr₁⟩
  let ev := (adj.counit.app T).left.toFunctor
  have hu : (pullFunctor F).map u ≫ adj.counit.app T = tagMap F P false :=
    (adj.homEquiv_counit P T u).symm.trans ((adj.homEquiv P T).symm_apply_apply _)
  have hw : (pullFunctor F).map w ≫ adj.counit.app T = tagMap F Q true :=
    (adj.homEquiv_counit Q T w).symm.trans ((adj.homEquiv Q T).symm_apply_apply _)
  have h₀ : (ev.obj p₀).2 = Discrete.mk (ULift.up false) :=
    congrArg Prod.snd (CategoryTheory.Functor.congr_obj (congrArg Cat.Hom.toFunctor
      (congrArg Over.Hom.left hu)) (⟨ULift.up false, e, rfl⟩ : Pull F P))
  have h₁ : (ev.obj p₁).2 = Discrete.mk (ULift.up true) :=
    congrArg Prod.snd (CategoryTheory.Functor.congr_obj (congrArg Cat.Hom.toFunctor
      (congrArg Over.Hom.left hw)) (⟨ULift.up true, e, rfl⟩ : Pull F Q))
  have hd := Discrete.eq_of_hom (ev.map ((f, 𝟙 e) : p₀ ⟶ p₁)).2
  rw [h₀, h₁] at hd
  cases hd

def flipFunctor (A : Type v) : Cat.of (Chaos (Set A)) ⟶ Cat.of (Chaos (Set A)) :=
  (chaosFunctor (fun s : Chaos (Set A) => ⟨s.valᶜ⟩)).toCatHom

theorem flip_twice (A : Type v) : flipFunctor A ≫ flipFunctor A = 𝟙 _ := by
  apply Cat.Hom.ext
  refine CategoryTheory.Functor.ext (fun s => ?_) (fun _ _ _ => rfl)
  change Chaos.mk (s.valᶜᶜ) = s
  cases s
  simp

def flipIso (A : Type v) : Cat.of (Chaos (Set A)) ≅ Cat.of (Chaos (Set A)) where
  hom := flipFunctor A
  inv := flipFunctor A
  hom_inv_id := flip_twice A
  inv_hom_id := flip_twice A

theorem iso_exponentiable {C D : Cat.{v, v}} (f : C ⟶ D) [IsIso f] :
    OMA.S_mo_514816.IsExponentiableFunctor f := by
  letI : (Over.pullback f).IsEquivalence :=
    (Over.mapPullbackAdj f).isEquivalence_right_of_isEquivalence_left
  exact inferInstanceAs ((Over.pullback f).IsLeftAdjoint)

theorem no_separating_family (I : Type v) (G : I → OMA.S_mo_514816.CatExp.{v})
    (hG : ObjectProperty.IsSeparating (.ofObj G)) : False := by
  classical
  let B := Option (Σ i : I, (G i).of)
  let Y : OMA.S_mo_514816.CatExp.{v} := ⟨Cat.of (Chaos (Set B))⟩
  have hempty (i : I) (f : G i ⟶ Y) : IsEmpty (G i).of := by
    refine ⟨fun e => ?_⟩
    let inj : (G i).of → B := fun x => some ⟨i, x⟩
    have hinj : Function.Injective inj := by
      intro x y h
      exact sigma_mk_injective (i := i) (β := fun j : I => (G j).of) (Option.some.inj h)
    letI : Nonempty (G i).of := ⟨e⟩
    let extFun : B → Set B := fun b => (f.val.toFunctor.obj (Function.invFun inj b)).val
    apply Function.cantor_surjective extFun
    intro s
    obtain ⟨z, hz⟩ := exp_surjective f.val f.property e (Chaos.mk s)
    refine ⟨inj z, ?_⟩
    dsimp [extFun]
    rw [Function.leftInverse_invFun hinj z, hz]
  let c : Y ⟶ Y := ⟨(flipIso B).hom, iso_exponentiable (flipIso B).hom⟩
  have hc : c ≠ 𝟙 Y := by
    intro h
    have hh := CategoryTheory.Functor.congr_obj
      (congrArg (fun f : Y ⟶ Y => f.val.toFunctor) h) (Chaos.mk (∅ : Set B))
    have hs := congrArg Chaos.val hh
    change (∅ : Set B)ᶜ = ∅ at hs
    have : (none : B) ∈ (∅ : Set B) := hs ▸ (show (none : B) ∈ (∅ : Set B)ᶜ by simp)
    exact this
  apply hc
  apply hG c (𝟙 Y)
  intro H hH f
  obtain ⟨i⟩ := hH
  letI := hempty i f
  apply Subtype.ext
  apply Cat.Hom.ext
  exact CategoryTheory.Functor.ext
    (fun x => False.elim (isEmptyElim x : False))
    (fun x _ _ => False.elim (isEmptyElim x : False))

theorem not_locally_presentable :
    ¬ IsLocallyPresentable.{v} OMA.S_mo_514816.CatExp.{v} := by
  intro h
  letI := h
  obtain ⟨κ, hκ, hκC⟩ := IsLocallyPresentable.exists_cardinal OMA.S_mo_514816.CatExp.{v}
  letI := hκ
  letI := hκC
  obtain ⟨P, hPsmall, hP⟩ :=
    HasCardinalFilteredGenerator.exists_small_generator OMA.S_mo_514816.CatExp.{v} κ
  letI := hPsmall
  let G : Shrink.{v} (Subtype P) → OMA.S_mo_514816.CatExp.{v} :=
    fun i => ((equivShrink (Subtype P)).symm i).val
  apply no_separating_family _ G
  intro X Y f g hfg
  apply hP.isStrongGenerator.isSeparating f g
  intro H hH k
  apply hfg H ?_ k
  apply (ObjectProperty.ofObj_iff G H).2
  exact ⟨equivShrink (Subtype P) ⟨H, hH⟩, by simp [G]⟩

end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_514816.main) := by
  intro h
  exact OMA.Work.not_locally_presentable h.1
