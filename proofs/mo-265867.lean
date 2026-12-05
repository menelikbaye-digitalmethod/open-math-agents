import OMAStatements.S_mo_265867
import Mathlib

open CategoryTheory CategoryTheory.Limits

universe u

namespace OMA

def mo_P (X : Type u) [AddCommGroup X] : AddSubgroup (X × X) where
  carrier := {p | p.1 + p.1 = p.2 + p.2}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at *
    rw [add_add_add_comm, ha, hb, add_add_add_comm]
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg] at *
    rw [← neg_add, ha, neg_add]

def mo_mapHom {X Y : Type u} [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y) :
    mo_P X →+ mo_P Y where
  toFun p := ⟨(f p.1.1, f p.1.2), by
    have h : p.1.1 + p.1.1 = p.1.2 + p.1.2 := p.2
    show f p.1.1 + f p.1.1 = f p.1.2 + f p.1.2
    rw [← map_add, ← map_add, h]⟩
  map_zero' := by ext <;> simp
  map_add' := by intro a b; ext <;> simp

noncomputable def mo_F : AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} where
  obj X := AddCommGrpCat.of (mo_P X)
  map f := AddCommGrpCat.ofHom (mo_mapHom f.hom)
  map_id X := by ext <;> rfl
  map_comp f g := by ext <;> rfl

def mo_etaHom (X : Type u) [AddCommGroup X] : X →+ mo_P X where
  toFun x := ⟨(x, x), rfl⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def mo_muHom (X : Type u) [AddCommGroup X] : mo_P (mo_P X) →+ mo_P X where
  toFun q := ⟨(q.1.1.1.1, q.1.2.1.2), by
    have h1 : q.1.1.1.1 + q.1.1.1.1 = q.1.1.1.2 + q.1.1.1.2 := q.1.1.2
    have h2 : q.1.1 + q.1.1 = q.1.2 + q.1.2 := q.2
    have h3 : (q.1.1 + q.1.1).1.2 = (q.1.2 + q.1.2).1.2 := by rw [h2]
    show q.1.1.1.1 + q.1.1.1.1 = q.1.2.1.2 + q.1.2.1.2
    rw [h1]; exact h3⟩
  map_zero' := rfl
  map_add' _ _ := rfl

noncomputable def mo_T : Monad AddCommGrpCat.{u} where
  toFunctor := mo_F
  η := { app := fun X => AddCommGrpCat.ofHom (mo_etaHom X), naturality := by intros; ext <;> rfl }
  μ := { app := fun X => AddCommGrpCat.ofHom (mo_muHom X), naturality := by intros; ext <;> rfl }
  assoc := by intro X; ext <;> rfl
  left_unit := by intro X; ext <;> rfl
  right_unit := by intro X; ext <;> rfl

lemma mo_two {a b : ULift.{u} ℤ} (h : a + a = b + b) : a = b := by
  have h' : (a + a).down = (b + b).down := by rw [h]
  simp only [ULift.add_down] at h'
  ext; omega

lemma mo_h6 : IsIso (mo_T.μ.app (AddCommGrpCat.of (ULift.{u} ℤ))) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · rintro ⟨⟨⟨⟨a, b⟩, hab⟩, ⟨⟨c, d⟩, hcd⟩⟩, hq⟩ ⟨⟨⟨⟨a', b'⟩, hab'⟩, ⟨⟨c', d'⟩, hcd'⟩⟩, hq'⟩ h
    have e1 : a = b := mo_two hab
    have e2 : c = d := mo_two hcd
    have e1' : a' = b' := mo_two hab'
    have e2' : c' = d' := mo_two hcd'
    have hq2 : (⟨(a, b), hab⟩ + ⟨(a, b), hab⟩ : mo_P (ULift.{u} ℤ)) = ⟨(c, d), hcd⟩ + ⟨(c, d), hcd⟩ := hq
    have hq2' : (⟨(a', b'), hab'⟩ + ⟨(a', b'), hab'⟩ : mo_P (ULift.{u} ℤ)) = ⟨(c', d'), hcd'⟩ + ⟨(c', d'), hcd'⟩ := hq'
    have e3 : a = c := mo_two (congrArg (fun z : mo_P (ULift.{u} ℤ) => z.1.1) hq2)
    have e3' : a' = c' := mo_two (congrArg (fun z : mo_P (ULift.{u} ℤ) => z.1.1) hq2')
    have e4 : a = a' := congrArg (fun z : mo_P (ULift.{u} ℤ) => z.1.1) h
    subst e1 e2 e1' e2' e3 e3' e4
    rfl
  · rintro ⟨⟨a, b⟩, hab⟩
    have e : a = b := mo_two hab
    subst e
    exact ⟨⟨(⟨(a, a), rfl⟩, ⟨(a, a), rfl⟩), rfl⟩, rfl⟩

lemma mo_notIso : ¬ IsIso (mo_T.μ.app (AddCommGrpCat.of (ULift.{u} (ZMod 2)))) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  rintro ⟨hinj, -⟩
  have h := @hinj ⟨(⟨(0, 0), rfl⟩, ⟨(0, 0), rfl⟩), rfl⟩ ⟨(⟨(0, ULift.up 1), rfl⟩, ⟨(0, 0), rfl⟩), rfl⟩ rfl
  have h2 := congrArg (fun z : mo_P (mo_P (ULift.{u} (ZMod 2))) => z.1.1.1.2.down) h
  exact absurd h2 (by decide)


lemma mo_h3 : ¬ (PreservesFiniteLimits mo_T.{u}.toFunctor ∧ PreservesFiniteColimits mo_T.{u}.toFunctor) := by
  rintro ⟨_, _⟩
  let e : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ AddCommGrpCat.of (ULift.{u} (ZMod 2)) :=
    AddCommGrpCat.ofHom ((AddEquiv.ulift.symm.toAddMonoidHom.comp (Int.castAddHom (ZMod 2))).comp
      AddEquiv.ulift.toAddMonoidHom)
  have : Epi e := (AddCommGrpCat.epi_iff_surjective e).2 (by
    intro y
    refine ⟨ULift.up (y.down.val : ℤ), ?_⟩
    apply ULift.ext
    show (((y.down.val : ℕ) : ℤ) : ZMod 2) = y.down
    rw [Int.cast_natCast, ZMod.natCast_zmod_val])
  have : Epi (mo_T.{u}.toFunctor.map e) := preserves_epi_of_preservesColimit _ e
  have he := (AddCommGrpCat.epi_iff_surjective (mo_T.{u}.toFunctor.map e)).1 inferInstance
  obtain ⟨⟨⟨a, b⟩, hab⟩, h⟩ := he ⟨(0, ULift.up 1), rfl⟩
  have hab' : a = b := mo_two hab
  subst hab'
  have h1 := congrArg (fun z : mo_P (ULift.{u} (ZMod 2)) => z.1.1) h
  have h2 := congrArg (fun z : mo_P (ULift.{u} (ZMod 2)) => z.1.2) h
  have h3 : (0 : ULift.{u} (ZMod 2)) = ULift.up 1 := h1.symm.trans h2
  exact absurd (congrArg ULift.down h3) (by decide)

lemma mo_proj : Projective (AddCommGrpCat.of (ULift.{u} ℤ)) where
  factors {E X} f e _ := by
    obtain ⟨y, hy⟩ := (AddCommGrpCat.epi_iff_surjective e).1 inferInstance (f.hom (ULift.up 1))
    refine ⟨AddCommGrpCat.ofHom (uliftZMultiplesHom E y), ?_⟩
    ext ⟨n⟩
    have hn : (ULift.up n : ULift.{u} ℤ) = n • ULift.up 1 := by ext; simp
    have lhs : (uliftZMultiplesHom E y) (ULift.up n) = n • y := by
      rfl
    have hy' : e.hom y = f.hom (ULift.up 1) := hy
    change e.hom ((uliftZMultiplesHom E y) (ULift.up n)) = f.hom (ULift.up n)
    rw [lhs, map_zsmul, hy', ← map_zsmul, ← hn]

lemma mo_h4b (J : Type u) [Category.{u} J] [IsFiltered J] :
    PreservesColimitsOfShape J (coyoneda.obj (Opposite.op (AddCommGrpCat.of (ULift.{u} ℤ)))) :=
  preservesColimitsOfShape_of_natIso AddCommGrpCat.coyonedaObjIsoForget.symm

lemma mo_sep : IsSeparator (AddCommGrpCat.of (ULift.{u} ℤ)) :=
  (isSeparator_iff_faithful_coyoneda_obj _).2
    (Functor.Faithful.of_iso AddCommGrpCat.coyonedaObjIsoForget.symm)

lemma mo_epi (X : AddCommGrpCat.{u}) :
    Epi (Sigma.desc (fun f : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ X => f)) :=
  (isSeparator_iff_epi _).1 mo_sep X

lemma mo_h5 (X : AddCommGrpCat.{u}) : ∃ (I₁ I₀ : Type u) (a : I₁ → Fin 1) (b : I₀ → Fin 1)
    (d : (∐ fun j => (fun _ : Fin 1 => AddCommGrpCat.of (ULift.{u} ℤ)) (a j)) ⟶
      (∐ fun j => (fun _ : Fin 1 => AddCommGrpCat.of (ULift.{u} ℤ)) (b j)))
    (q : (∐ fun j => (fun _ : Fin 1 => AddCommGrpCat.of (ULift.{u} ℤ)) (b j)) ⟶ X)
    (h : d ≫ q = 0), Nonempty (IsColimit (CokernelCofork.ofπ q h)) := by
  let q : (∐ fun _ : (AddCommGrpCat.of (ULift.{u} ℤ) ⟶ X) => AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ X :=
    Sigma.desc (fun f => f)
  haveI : Epi q := mo_epi X
  let p : (∐ fun _ : (AddCommGrpCat.of (ULift.{u} ℤ) ⟶ kernel q) => AddCommGrpCat.of (ULift.{u} ℤ))
      ⟶ kernel q := Sigma.desc (fun f => f)
  haveI : Epi p := mo_epi (kernel q)
  refine ⟨AddCommGrpCat.of (ULift.{u} ℤ) ⟶ kernel q, AddCommGrpCat.of (ULift.{u} ℤ) ⟶ X,
    fun _ => 0, fun _ => 0, p ≫ kernel.ι q, q, by simp, ⟨?_⟩⟩
  have hq : IsColimit (CokernelCofork.ofπ (f := kernel.ι q) q (kernel.condition q)) :=
    Abelian.epiIsCokernelOfKernel (Fork.ofι (kernel.ι q) (by simp)) (kernelIsKernel q)
  have key : ∀ {Z' : AddCommGrpCat.{u}} (g' : _ ⟶ Z'), (p ≫ kernel.ι q) ≫ g' = 0 →
      kernel.ι q ≫ g' = 0 := fun g' hg' =>
    (cancel_epi p).1 (by rw [comp_zero, ← Category.assoc]; exact hg')
  refine CokernelCofork.IsColimit.ofπ _ _
    (fun g' hg' => hq.desc (CokernelCofork.ofπ g' (key g' hg'))) ?_ ?_
  · intro Z' g' hg'
    exact hq.fac (CokernelCofork.ofπ g' (key g' hg')) WalkingParallelPair.one
  · intro Z' g' hg' m hm
    apply Cofork.IsColimit.hom_ext hq
    change q ≫ m = q ≫ _
    rw [hm]
    exact (hq.fac (CokernelCofork.ofπ g' (key g' hg')) WalkingParallelPair.one).symm


lemma mo_surj {J : Type u} [Category.{u} J] {K : J ⥤ AddCommGrpCat.{u}} {c : Cocone K}
    (hc : IsColimit ((forget AddCommGrpCat.{u}).mapCocone c)) (x : c.pt) :
    ∃ j y, (c.ι.app j).hom y = x :=
  Types.jointly_surjective_of_isColimit hc x

lemma mo_eq_iff {J : Type u} [Category.{u} J] [IsFiltered J] {K : J ⥤ AddCommGrpCat.{u}}
    {c : Cocone K} (hc : IsColimit ((forget AddCommGrpCat.{u}).mapCocone c)) {i j : J}
    (x : K.obj i) (y : K.obj j) :
    (c.ι.app i).hom x = (c.ι.app j).hom y ↔
      ∃ k, ∃ (f : i ⟶ k) (g : j ⟶ k), (K.map f).hom x = (K.map g).hom y :=
  Types.FilteredColimit.isColimit_eq_iff (K ⋙ forget AddCommGrpCat.{u}) hc

lemma mo_w {J : Type u} [Category.{u} J] {K : J ⥤ AddCommGrpCat.{u}} (c : Cocone K) {i j : J}
    (f : i ⟶ j) (x : K.obj i) : (c.ι.app j).hom ((K.map f).hom x) = (c.ι.app i).hom x := by
  rw [← c.w f]; rfl

lemma mo_comp {J : Type u} [Category.{u} J] (K : J ⥤ AddCommGrpCat.{u}) {i j k : J}
    (f : i ⟶ j) (g : j ⟶ k) (x : K.obj i) :
    (K.map (f ≫ g)).hom x = (K.map g).hom ((K.map f).hom x) := by
  rw [K.map_comp]; rfl

lemma mo_h1F (J : Type u) [Category.{u} J] [IsFiltered J] :
    PreservesColimitsOfShape J mo_F.{u} := by
  have : PreservesColimitsOfShape J (mo_F.{u} ⋙ forget AddCommGrpCat.{u}) := by
    constructor
    intro K
    constructor
    intro c hc
    have hc' := isColimitOfPreserves (forget AddCommGrpCat.{u}) hc
    refine ⟨Types.FilteredColimit.isColimitOf _ _ ?_ ?_⟩
    · intro x
      obtain ⟨⟨a, b⟩, hab⟩ := x
      have hab' : a + a = b + b := hab
      obtain ⟨i₁, a', rfl⟩ := mo_surj hc' a
      obtain ⟨i₂, b', rfl⟩ := mo_surj hc' b
      obtain ⟨a'', ha''⟩ : ∃ z : K.obj (IsFiltered.max i₁ i₂),
          (c.ι.app (IsFiltered.max i₁ i₂)).hom z = (c.ι.app i₁).hom a' :=
        ⟨_, mo_w c (IsFiltered.leftToMax i₁ i₂) a'⟩
      obtain ⟨b'', hb''⟩ : ∃ z : K.obj (IsFiltered.max i₁ i₂),
          (c.ι.app (IsFiltered.max i₁ i₂)).hom z = (c.ι.app i₂).hom b' :=
        ⟨_, mo_w c (IsFiltered.rightToMax i₁ i₂) b'⟩
      have h2 : (c.ι.app (IsFiltered.max i₁ i₂)).hom (a'' + a'') =
          (c.ι.app (IsFiltered.max i₁ i₂)).hom (b'' + b'') := by
        rw [map_add, map_add, ha'', hb'']; exact hab'
      obtain ⟨l, f, g, hfg⟩ := (mo_eq_iff hc' _ _).1 h2
      have hcond : f ≫ IsFiltered.coeqHom f g = g ≫ IsFiltered.coeqHom f g :=
        IsFiltered.coeq_condition f g
      refine ⟨IsFiltered.coeq f g, ⟨((K.map (f ≫ IsFiltered.coeqHom f g)).hom a'',
        (K.map (f ≫ IsFiltered.coeqHom f g)).hom b''), ?_⟩, ?_⟩
      · show (K.map (f ≫ IsFiltered.coeqHom f g)).hom a'' + (K.map (f ≫ IsFiltered.coeqHom f g)).hom a'' =
            (K.map (f ≫ IsFiltered.coeqHom f g)).hom b'' + (K.map (f ≫ IsFiltered.coeqHom f g)).hom b''
        rw [← map_add, ← map_add]
        have e1 : (K.map (f ≫ IsFiltered.coeqHom f g)).hom (a'' + a'') =
            (K.map (IsFiltered.coeqHom f g)).hom ((K.map f).hom (a'' + a'')) := mo_comp K _ _ _
        have e2 : (K.map (f ≫ IsFiltered.coeqHom f g)).hom (b'' + b'') =
            (K.map (IsFiltered.coeqHom f g)).hom ((K.map g).hom (b'' + b'')) := by
          rw [hcond]; exact mo_comp K _ _ _
        rw [e1, e2, hfg]
      · apply Subtype.ext
        apply Prod.ext
        · show (c.ι.app i₁).hom a' =
            (c.ι.app (IsFiltered.coeq f g)).hom ((K.map (f ≫ IsFiltered.coeqHom f g)).hom a'')
          rw [mo_w, ha'']
        · show (c.ι.app i₂).hom b' =
            (c.ι.app (IsFiltered.coeq f g)).hom ((K.map (f ≫ IsFiltered.coeqHom f g)).hom b'')
          rw [mo_w, hb'']
    · rintro i j ⟨⟨a, b⟩, hab⟩ ⟨⟨a', b'⟩, hab'⟩ hxy
      have h1 : (c.ι.app i).hom a = (c.ι.app j).hom a' :=
        congrArg (fun z : mo_P (c.pt : Type u) => z.1.1) hxy
      have h2 : (c.ι.app i).hom b = (c.ι.app j).hom b' :=
        congrArg (fun z : mo_P (c.pt : Type u) => z.1.2) hxy
      obtain ⟨k₁, f₁, g₁, e₁⟩ := (mo_eq_iff hc' _ _).1 h1
      obtain ⟨k₂, f₂, g₂, e₂⟩ := (mo_eq_iff hc' _ _).1 h2
      obtain ⟨s, α, β, hα, hβ⟩ := IsFiltered.bowtie f₁ f₂ g₁ g₂
      refine ⟨s, f₁ ≫ α, g₁ ≫ α, ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · show (K.map (f₁ ≫ α)).hom a = (K.map (g₁ ≫ α)).hom a'
        rw [mo_comp, mo_comp, e₁]
      · show (K.map (f₁ ≫ α)).hom b = (K.map (g₁ ≫ α)).hom b'
        rw [hα, hβ, mo_comp, mo_comp, e₂]
  have : ReflectsColimitsOfShape J (forget AddCommGrpCat.{u}) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  exact preservesColimitsOfShape_of_reflects_of_preserves mo_F.{u} (forget AddCommGrpCat.{u})

lemma mo_h1 (J : Type u) [Category.{u} J] [IsFiltered J] :
    PreservesColimitsOfShape J mo_T.{u}.toFunctor := mo_h1F J


lemma mo_presCoprod {C : Type*} [Category C] {D : Type*} [Category D] [HasFiniteCoproducts C]
    (F : C ⥤ D) (α : Type*) [HasColimitsOfShape (Finset (Discrete α)) C]
    [PreservesFiniteCoproducts F] [PreservesColimitsOfShape (Finset (Discrete α)) F] :
    PreservesColimitsOfShape (Discrete α) F := by
  constructor
  intro K
  let L := CoproductsFromFiniteFiltered.liftToFinsetObj K
  let ιS : ∀ (S : Finset (Discrete α)) (x : S), K.obj x.1 ⟶ L.obj S :=
    fun S x => Sigma.ι (fun x : S => K.obj x) x
  have hL : IsColimit (F.mapCocone (colimit.cocone L)) :=
    isColimitOfPreserves F (colimit.isColimit L)
  have hS : ∀ S : Finset (Discrete α),
      IsColimit (F.mapCocone (Cofan.mk (L.obj S) (Sigma.ι (fun x : S => K.obj x)))) :=
    fun S => isColimitOfPreserves F (coproductIsCoproduct _)
  refine preservesColimit_of_preserves_colimit_cocone
    (CoproductsFromFiniteFiltered.liftToFinsetColimitCocone K).isColimit ?_
  let gS : ∀ (s : Cocone (K ⋙ F)) (S : Finset (Discrete α)), F.obj (L.obj S) ⟶ s.pt :=
    fun s S => (hS S).desc ⟨s.pt, Discrete.natTrans (fun x => s.ι.app x.as.1)⟩
  have hgS : ∀ (s : Cocone (K ⋙ F)) (S : Finset (Discrete α)) (x : S),
      F.map (ιS S x) ≫ gS s S = s.ι.app x.1 :=
    fun s S x => (hS S).fac _ ⟨x⟩
  have hext : ∀ (S : Finset (Discrete α)) {W : D} (φ ψ : F.obj (L.obj S) ⟶ W),
      (∀ x : S, F.map (ιS S x) ≫ φ = F.map (ιS S x) ≫ ψ) → φ = ψ :=
    fun S W φ ψ h => (hS S).hom_ext (fun ⟨x⟩ => h x)
  have hι : ∀ (S : Finset (Discrete α)) (x : S),
      ιS S x ≫ colimit.ι L S = ιS {x.1} ⟨x.1, by simp⟩ ≫ colimit.ι L {x.1} := by
    intro S x
    rw [← colimit.w L (homOfLE (Finset.singleton_subset_iff.2 x.2))]
    simp [ιS, L, CoproductsFromFiniteFiltered.liftToFinsetObj]
  have hnat : ∀ (s : Cocone (K ⋙ F)) (S S' : Finset (Discrete α)) (h : S ⟶ S'),
      F.map (L.map h) ≫ gS s S' = gS s S := by
    intro s S S' h
    apply hext S
    intro x
    rw [← F.map_comp_assoc, hgS]
    have e : ιS S x ≫ L.map h = ιS S' ⟨x.1, h.down.down x.2⟩ := by
      simp [ιS, L, CoproductsFromFiniteFiltered.liftToFinsetObj]
    rw [e, hgS]
  let cs : ∀ s : Cocone (K ⋙ F), Cocone (L ⋙ F) := fun s =>
    { pt := s.pt
      ι := { app := fun S => gS s S
             naturality := by
               intro S S' h
               simp only [Functor.comp_obj, Functor.comp_map, Functor.const_obj_obj,
                 Functor.const_obj_map, Category.comp_id]
               exact hnat s S S' h } }
  let dd : ∀ s : Cocone (K ⋙ F), F.obj (colimit L) ⟶ s.pt := fun s => hL.desc (cs s)
  have hdd : ∀ (s : Cocone (K ⋙ F)) (S : Finset (Discrete α)),
      F.map (colimit.ι L S) ≫ dd s = gS s S := fun s S => hL.fac (cs s) S
  exact
    { desc := fun s => dd s
      fac := fun s j => by
        change F.map (ιS {j} ⟨j, by simp⟩ ≫ colimit.ι L {j}) ≫ dd s = s.ι.app j
        rw [F.map_comp, Category.assoc, hdd]
        exact hgS s {j} ⟨j, by simp⟩
      uniq := fun s m hm => by
        let m' : F.obj (colimit L) ⟶ s.pt := m
        have hm' : ∀ j : Discrete α,
            F.map (ιS {j} ⟨j, by simp⟩) ≫ F.map (colimit.ι L {j}) ≫ m' = s.ι.app j := by
          intro j
          rw [← Category.assoc, ← F.map_comp]
          exact hm j
        change m' = dd s
        apply hL.hom_ext
        intro S
        change F.map (colimit.ι L S) ≫ m' = F.map (colimit.ι L S) ≫ dd s
        rw [hdd]
        apply hext S
        intro x
        rw [hgS, ← Category.assoc, ← F.map_comp, hι S x, F.map_comp, Category.assoc]
        exact hm' x.1 }

lemma mo_h2 (I : Type u) : PreservesColimitsOfShape (Discrete I) mo_T.{u}.toFunctor := by
  have : mo_F.{u}.Additive := ⟨by intros; ext <;> rfl⟩
  have : PreservesColimitsOfShape (Finset (Discrete I)) mo_F.{u} := mo_h1F _
  exact mo_presCoprod mo_F.{u} I

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_265867.main := by
  intro H
  exact OMA.mo_notIso (H AddCommGrpCat OMA.mo_T 1 (fun _ => AddCommGrpCat.of (ULift ℤ))
    OMA.mo_h1 OMA.mo_h2 OMA.mo_h3 (fun _ => ⟨OMA.mo_proj, OMA.mo_h4b⟩) OMA.mo_h5
    (fun _ => OMA.mo_h6) _)
