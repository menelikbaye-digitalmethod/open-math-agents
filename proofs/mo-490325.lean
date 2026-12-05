import OMAStatements.S_mo_490325
import Mathlib

/-!
# Disproof of MO 490325: The Duskin nerve does not commute with functor categories

Source: https://mathoverflow.net/questions/490325
Credit: @Andyi955

Take `C = LocallyDiscrete (Fin 2)` (the walking arrow `0 → 1`) and `D = B2Z2` (the strict
`(2, 1)`-category with one object, one `1`-morphism, and `2`-morphisms `Bool` under `xor`, i.e.,
`B^2(Z/2)`). Both are small `(2, 1)`-categories.

We show that the `1`-simplices of `(ihom (duskinNerve C)).obj (duskinNerve B2Z2)` receive an
injection from `Bool × Bool` (size `4`), while the `1`-simplices of
`duskinNerve (FunULax C B2Z2)` inject into `Bool` (size `2`). Thus there is no isomorphism of
simplicial sets between them.
-/

namespace MO490325Disproof

open CategoryTheory Bicategory Opposite Simplicial OMA.S_mo_490325
open scoped MonoidalCategory Pseudofunctor.StrongTrans

/-- The walking arrow `0 → 1` viewed as a locally discrete bicategory. -/
abbrev ArrowCat : Type := LocallyDiscrete (Fin 2)

/-- The walking arrow is a `(2, 1)`-category. -/
instance : Bicategory.IsLocallyGroupoid ArrowCat := fun _ _ =>
  ⟨fun {f g} η => by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    exact ⟨⟨𝟙 f, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩

/-- The unique non-identity `1`-morphism `0 → 1` in `ArrowCat`. -/
def arrow01 : (LocallyDiscrete.mk (0 : Fin 2) : ArrowCat) ⟶ LocallyDiscrete.mk 1 :=
  Discrete.mk (homOfLE (by decide : (0 : Fin 2) ≤ 1))

/-- The unique `1`-morphism of `B2Z2`. -/
inductive B2Z2Hom : Type where
  | one : B2Z2Hom
  deriving DecidableEq

instance : Subsingleton B2Z2Hom :=
  ⟨fun a b => by cases a; cases b; rfl⟩

/-- The hom-groupoid of `B2Z2`: one object with endomorphism group `Z/2` (`Bool` under `xor`). -/
instance : Category.{0} B2Z2Hom where
  Hom _ _ := Bool
  id _ := false
  comp a b := Bool.xor a b
  id_comp _ := Bool.false_xor _
  comp_id _ := Bool.xor_false _
  assoc _ _ _ := Bool.xor_assoc _ _ _

instance : IsGroupoid B2Z2Hom :=
  ⟨fun {X Y} (b : Bool) => by
    cases X; cases Y
    exact ⟨⟨b, Bool.xor_self b, Bool.xor_self b⟩⟩⟩

/-- The strict `(2, 1)`-category `B^2(Z/2)`: one object, one `1`-morphism, `2`-morphisms `Z/2`. -/
inductive B2Z2 : Type where
  | star : B2Z2
  deriving DecidableEq

instance : Subsingleton B2Z2 :=
  ⟨fun a b => by cases a; cases b; rfl⟩

instance : Bicategory.{0, 0} B2Z2 where
  Hom _ _ := B2Z2Hom
  id _ := B2Z2Hom.one
  comp _ _ := B2Z2Hom.one
  homCategory _ _ := inferInstance
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := Iso.refl B2Z2Hom.one
  leftUnitor _ := Iso.refl B2Z2Hom.one
  rightUnitor _ := Iso.refl B2Z2Hom.one
  whisker_exchange η θ := Bool.xor_comm θ η
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by
    intros
    change _ = Bool.xor false (Bool.xor _ false)
    simp
  comp_whiskerLeft := by
    intros
    change _ = Bool.xor false (Bool.xor _ false)
    simp
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by
    intros
    change _ = Bool.xor false (Bool.xor _ false)
    simp
  whiskerRight_comp := by
    intros
    change _ = Bool.xor false (Bool.xor _ false)
    simp
  pentagon := by intros; rfl
  triangle := by intros; rfl

instance : Bicategory.IsLocallyGroupoid B2Z2 :=
  fun _ _ => inferInstanceAs (IsGroupoid B2Z2Hom)

/-- Extract the underlying `Bool` from any `2`-morphism in `B2Z2`. -/
def toBool {x y : B2Z2} {f g : x ⟶ y} (α : f ⟶ g) : Bool := α

/-- In `ArrowCat`, every composable pair of `1`-morphisms has either the left or right factor
equal to an identity, so `mapComp` of a strictly unitary lax functor out of `ArrowCat` is
uniquely determined by `obj`, `map`, `map_id`, and `map₂`. -/
lemma ulax_fin2_eq {B : Type} [Bicategory.{0, 0} B]
    {F G : StrictlyUnitaryLaxFunctor ArrowCat B}
    (hobj : F.obj = G.obj)
    (hmap01 : HEq (F.map arrow01) (G.map arrow01)) : F = G := by
  have hmap_all : ∀ (a b : ArrowCat) (f : a ⟶ b), HEq (F.map f) (G.map f) := by
    intro a b f
    by_cases hab : a = b
    · subst hab
      have hf : f = 𝟙 a := Discrete.ext (Subsingleton.elim _ _)
      subst hf
      rw [F.map_id, G.map_id]
      have hid : ∀ {X Y : B}, X = Y → HEq (𝟙 X) (𝟙 Y) := by rintro X _ rfl; rfl
      exact hid (congrFun hobj a)
    · have hle : a.as ≤ b.as := leOfHom f.as
      have ha : a = LocallyDiscrete.mk 0 := by
        cases a with | mk av =>
        cases b with | mk bv =>
        have hne : av ≠ bv := fun h => hab (congrArg LocallyDiscrete.mk h)
        fin_cases av <;> fin_cases bv <;> simp_all
      have hb : b = LocallyDiscrete.mk 1 := by
        cases a with | mk av =>
        cases b with | mk bv =>
        have hne : av ≠ bv := fun h => hab (congrArg LocallyDiscrete.mk h)
        fin_cases av <;> fin_cases bv <;> simp_all
      subst ha; subst hb
      have hf : f = arrow01 := Discrete.ext (Subsingleton.elim _ _)
      subst hf
      exact hmap01
  cases F with
  | mk Flax Fmid FmidEq =>
  cases G with
  | mk Glax Gmid GmidEq =>
  cases Flax with
  | mk Fprel FmapId FmapComp FnatL FnatR Fassoc Flun Frun =>
  cases Glax with
  | mk Gprel GmapId GmapComp GnatL GnatR Gassoc Glun Grun =>
  cases Fprel with
  | mk Fstruct Fmap₂_id Fmap₂_comp =>
  cases Gprel with
  | mk Gstruct Gmap₂_id Gmap₂_comp =>
  cases Fstruct with
  | mk Fpref Fmap₂ =>
  cases Gstruct with
  | mk Gpref Gmap₂ =>
  cases Fpref with
  | mk Fobj Fmap =>
  cases Gpref with
  | mk Gobj Gmap =>
  dsimp at hobj hmap_all Fmid FmidEq Gmid GmidEq FnatL FnatR Fassoc Flun Frun GnatL GnatR Gassoc Glun Grun
  subst hobj
  have hmap_eq : @Fmap = @Gmap := by
    funext a b f
    exact eq_of_heq (hmap_all a b f)
  subst hmap_eq
  have hmap₂_eq : @Fmap₂ = @Gmap₂ := by
    funext a b f g η
    obtain rfl := LocallyDiscrete.eq_of_hom η
    have hη : η = 𝟙 f := Subsingleton.elim _ _
    subst hη
    exact (Fmap₂_id f).trans (Gmap₂_id f).symm
  subst hmap₂_eq
  have hmapId_eq : FmapId = GmapId := by
    funext a
    rw [FmidEq, GmidEq]
  subst hmapId_eq
  have hmapComp_eq : @FmapComp = @GmapComp := by
    funext a b c f g
    have habc : a = b ∨ b = c := by
      cases a with | mk av =>
      cases b with | mk bv =>
      cases c with | mk cv =>
      have h1 : av ≤ bv := leOfHom f.as
      have h2 : bv ≤ cv := leOfHom g.as
      fin_cases av <;> fin_cases bv <;> fin_cases cv <;> simp_all
    rcases habc with rfl | rfl
    · have hf : f = 𝟙 a := Discrete.ext (Subsingleton.elim _ _)
      subst hf
      have h1 := Flun g
      have h2 := Glun g
      have h3 : (Bicategory.leftUnitor (Fmap g)).inv ≫ FmapId a ▷ Fmap g ≫ FmapComp (𝟙 a) g =
          (Bicategory.leftUnitor (Fmap g)).inv ≫ FmapId a ▷ Fmap g ≫ GmapComp (𝟙 a) g := by
        rw [← h1, ← h2]
      have h4 := (cancel_epi (Bicategory.leftUnitor (Fmap g)).inv).mp h3
      have : IsIso (FmapId a) := by
        rw [FmidEq a]
        infer_instance
      have : IsIso (FmapId a ▷ Fmap g) := inferInstance
      exact (cancel_epi (FmapId a ▷ Fmap g)).mp h4
    · have hg : g = 𝟙 b := Discrete.ext (Subsingleton.elim _ _)
      subst hg
      have h1 := Frun f
      have h2 := Grun f
      have h3 : (Bicategory.rightUnitor (Fmap f)).inv ≫ Fmap f ◁ FmapId b ≫ FmapComp f (𝟙 b) =
          (Bicategory.rightUnitor (Fmap f)).inv ≫ Fmap f ◁ FmapId b ≫ GmapComp f (𝟙 b) := by
        rw [← h1, ← h2]
      have h4 := (cancel_epi (Bicategory.rightUnitor (Fmap f)).inv).mp h3
      have : IsIso (FmapId b) := by
        rw [FmidEq b]
        infer_instance
      have : IsIso (Fmap f ◁ FmapId b) := inferInstance
      exact (cancel_epi (Fmap f ◁ FmapId b)).mp h4
  subst hmapComp_eq
  rfl

/-- There is at most one strictly unitary lax functor `ArrowCat → B2Z2`. -/
instance : Subsingleton (StrictlyUnitaryLaxFunctor ArrowCat B2Z2) :=
  ⟨fun F G => ulax_fin2_eq (funext fun _ => Subsingleton.elim _ _)
    (by
      have hheq : ∀ {x y x' y' : B2Z2} (f : x ⟶ y) (g : x' ⟶ y'), HEq f g := by
        intro x y x' y' f g
        cases x; cases y; cases x'; cases y'
        exact heq_of_eq (Subsingleton.elim (α := B2Z2Hom) f g)
      exact hheq (F.map arrow01) (G.map arrow01))⟩

/-- A strong transformation between functors `ArrowCat → B2Z2` is determined by its
naturality `2`-morphism on `arrow01`. -/
lemma strongTrans_hom_eq_of_arrow01
    {F G : FunULax ArrowCat B2Z2}
    {ηh θh : Pseudofunctor.StrongTrans (ulaxToPseudofunctor F) (ulaxToPseudofunctor G)}
    (h01 : toBool (ηh.naturality arrow01).hom = toBool (θh.naturality arrow01).hom) :
    ηh = θh := by
  cases ηh with
  | mk ηapp ηnat ηnn ηid ηcomp =>
  cases θh with
  | mk θapp θnat θnn θid θcomp =>
  dsimp at h01 ⊢
  have happ : ηapp = θapp := funext fun _ => Subsingleton.elim (α := B2Z2Hom) _ _
  subst happ
  have hnat : @ηnat = @θnat := by
    funext a b f
    apply Iso.ext
    by_cases hab : a = b
    · subst hab
      have hf : f = 𝟙 a := Discrete.ext (Subsingleton.elim _ _)
      subst hf
      have h1 := ηid a
      have h2 := θid a
      have h3 : (ηnat (𝟙 a)).hom ≫ Bicategory.whiskerLeft (ηapp a) ((ulaxToPseudofunctor G).mapId a).hom =
          (θnat (𝟙 a)).hom ≫ Bicategory.whiskerLeft (ηapp a) ((ulaxToPseudofunctor G).mapId a).hom := by
        rw [h1, h2]
      exact (cancel_mono (Bicategory.whiskerLeft (ηapp a) ((ulaxToPseudofunctor G).mapId a).hom)).mp h3
    · have hle : a.as ≤ b.as := leOfHom f.as
      have ha : a = LocallyDiscrete.mk 0 := by
        cases a with | mk av =>
        cases b with | mk bv =>
        have hne : av ≠ bv := fun h => hab (congrArg LocallyDiscrete.mk h)
        fin_cases av <;> fin_cases bv <;> simp_all
      have hb : b = LocallyDiscrete.mk 1 := by
        cases a with | mk av =>
        cases b with | mk bv =>
        have hne : av ≠ bv := fun h => hab (congrArg LocallyDiscrete.mk h)
        fin_cases av <;> fin_cases bv <;> simp_all
      subst ha; subst hb
      have hf : f = arrow01 := Discrete.ext (Subsingleton.elim _ _)
      subst hf
      exact h01
  subst hnat
  rfl

lemma strongTrans_eq_of_arrow01
    {F G : FunULax ArrowCat B2Z2}
    {η θ : F ⟶ G}
    (h01 : toBool (η.hom.naturality arrow01).hom = toBool (θ.hom.naturality arrow01).hom) :
    η = θ :=
  Bicategory.InducedBicategory.Hom.ext (strongTrans_hom_eq_of_arrow01 h01)

/-- Projection from `1`-simplices of `N^D(Fun_ULax(ArrowCat, B2Z2))` to `Bool`. -/
noncomputable def rhsProj (Φ : (duskinNerve (FunULax ArrowCat B2Z2)).obj (op ⦋1⦌)) : Bool :=
  toBool ((Φ.map arrow01).hom.naturality arrow01).hom

lemma rhsProj_injective : Function.Injective rhsProj := by
  intro Φ₁ Φ₂ h
  have : Subsingleton (FunULax ArrowCat B2Z2) :=
    inferInstanceAs (Subsingleton (StrictlyUnitaryLaxFunctor ArrowCat B2Z2))
  have hobj : Φ₁.obj = Φ₂.obj := funext fun _ => Subsingleton.elim _ _
  refine ulax_fin2_eq hobj ?_
  have h0 : Φ₁.obj (LocallyDiscrete.mk 0) = Φ₂.obj (LocallyDiscrete.mk 0) := congrFun hobj _
  have h1 : Φ₁.obj (LocallyDiscrete.mk 1) = Φ₂.obj (LocallyDiscrete.mk 1) := congrFun hobj _
  have hmap : ∀ {X₀ X₁ Y₀ Y₁ : FunULax ArrowCat B2Z2}
      (hx : X₀ = Y₀) (hy : X₁ = Y₁)
      (u : X₀ ⟶ X₁) (v : Y₀ ⟶ Y₁),
      toBool (u.hom.naturality arrow01).hom = toBool (v.hom.naturality arrow01).hom → HEq u v := by
    intro X₀ X₁ Y₀ Y₁ hx hy u v huv
    subst hx; subst hy
    exact heq_of_eq (strongTrans_eq_of_arrow01 huv)
  exact hmap h0 h1 (Φ₁.map arrow01) (Φ₂.map arrow01) h

/-- The normalized `2`-cocycle on `Δ[1] × Δ[1]` assigning `a` to the upper triangle
`(0,0) < (0,1) < (1,1)` and `b` to the lower triangle `(0,0) < (1,0) < (1,1)`. -/
def triVal (a b : Bool) (x y z : Fin 2 × Fin 2) : Bool :=
  if x = (0, 0) ∧ y = (0, 1) ∧ z = (1, 1) then a
  else if x = (0, 0) ∧ y = (1, 0) ∧ z = (1, 1) then b
  else false

lemma triVal_left (a b : Bool) (x z : Fin 2 × Fin 2) : triVal a b x x z = false := by
  unfold triVal
  split_ifs with h1 h2
  · exfalso
    have : (0 : Fin 2) = 1 := by
      have hx1 : x = (0, 0) := h1.1
      have hx2 : x = (0, 1) := h1.2.1
      have := hx1.symm.trans hx2
      exact congrArg Prod.snd this
    exact absurd this (by decide)
  · exfalso
    have : (0 : Fin 2) = 1 := by
      have hx1 : x = (0, 0) := h2.1
      have hx2 : x = (1, 0) := h2.2.1
      have := hx1.symm.trans hx2
      exact congrArg Prod.fst this
    exact absurd this (by decide)
  · rfl

lemma triVal_right (a b : Bool) (x y : Fin 2 × Fin 2) : triVal a b x y y = false := by
  unfold triVal
  split_ifs with h1 h2
  · exfalso
    have : (0 : Fin 2) = 1 := by
      have hy1 : y = (0, 1) := h1.2.1
      have hy2 : y = (1, 1) := h1.2.2
      have := hy1.symm.trans hy2
      exact congrArg Prod.fst this
    exact absurd this (by decide)
  · exfalso
    have : (0 : Fin 2) = 1 := by
      have hy1 : y = (1, 0) := h2.2.1
      have hy2 : y = (1, 1) := h2.2.2
      have := hy1.symm.trans hy2
      exact congrArg Prod.snd this
    exact absurd this (by decide)
  · rfl

lemma triVal_cocycle (a b : Bool) (x y z w : Fin 2 × Fin 2)
    (hxy1 : x.1 ≤ y.1) (hxy2 : x.2 ≤ y.2)
    (hyz1 : y.1 ≤ z.1) (hyz2 : y.2 ≤ z.2)
    (hzw1 : z.1 ≤ w.1) (hzw2 : z.2 ≤ w.2) :
    Bool.xor (triVal a b x y z) (triVal a b x z w) =
      Bool.xor (triVal a b y z w) (triVal a b x y w) := by
  by_cases h1 : x = y
  · subst h1; simp [triVal_left]
  · by_cases h2 : y = z
    · subst h2; simp [triVal_left, triVal_right]
    · by_cases h3 : z = w
      · subst h3; simp [triVal_right]
      · exfalso
        have s1 : x.1.val + x.2.val < y.1.val + y.2.val := by
          have : x.1.val < y.1.val ∨ x.2.val < y.2.val := by
            by_contra hc
            push Not at hc
            apply h1
            exact Prod.ext (Fin.ext (Nat.le_antisymm hxy1 hc.1))
              (Fin.ext (Nat.le_antisymm hxy2 hc.2))
          omega
        have s2 : y.1.val + y.2.val < z.1.val + z.2.val := by
          have : y.1.val < z.1.val ∨ y.2.val < z.2.val := by
            by_contra hc
            push Not at hc
            apply h2
            exact Prod.ext (Fin.ext (Nat.le_antisymm hyz1 hc.1))
              (Fin.ext (Nat.le_antisymm hyz2 hc.2))
          omega
        have s3 : z.1.val + z.2.val < w.1.val + w.2.val := by
          have : z.1.val < w.1.val ∨ z.2.val < w.2.val := by
            by_contra hc
            push Not at hc
            apply h3
            exact Prod.ext (Fin.ext (Nat.le_antisymm hzw1 hc.1))
              (Fin.ext (Nat.le_antisymm hzw2 hc.2))
          omega
        have hw1 : w.1.val ≤ 1 := Nat.lt_succ_iff.mp w.1.isLt
        have hw2 : w.2.val ≤ 1 := Nat.lt_succ_iff.mp w.2.isLt
        omega

/-- Coordinate pair in `Fin 2 × Fin 2` of vertex `i` of a simplex of `N^D(ArrowCat) ⊗ Δ[1]`. -/
def simplexCoord {k : SimplexCategoryᵒᵖ}
    (p : (duskinNerve ArrowCat ⊗ Δ[1]).obj k) (i : Fin (k.unop.len + 1)) : Fin 2 × Fin 2 :=
  ((p.1.obj (LocallyDiscrete.mk i)).as, (SSet.stdSimplex.objEquiv p.2).toOrderHom i)

/-- Build a strictly unitary lax functor `[n] → B2Z2` from a simplex of `N^D(ArrowCat) ⊗ Δ[1]`
using the `2`-cocycle `triVal a b`. -/
def lhsSimplex (a b : Bool) {k : SimplexCategoryᵒᵖ}
    (p : (duskinNerve ArrowCat ⊗ Δ[1]).obj k) :
    (duskinNerve B2Z2).obj k :=
  StrictlyUnitaryLaxFunctor.mk'
    { obj := fun _ => B2Z2.star
      map := fun _ => B2Z2Hom.one
      map_id := fun _ => rfl
      map₂ := fun _ => false
      map₂_id := fun _ => rfl
      map₂_comp := fun _ _ => rfl
      mapComp := fun {x y z} _ _ => triVal a b (simplexCoord p x.as)
        (simplexCoord p y.as) (simplexCoord p z.as)
      mapComp_naturality_left := by
        intros
        change Bool.xor _ false = Bool.xor false _
        simp
      mapComp_naturality_right := by
        intros
        change Bool.xor _ false = Bool.xor false _
        simp
      map₂_leftUnitor := fun {x y} _ => by
        change false = Bool.xor false (Bool.xor false (triVal a b (simplexCoord p x.as)
          (simplexCoord p x.as) (simplexCoord p y.as)))
        simp [triVal_left]
      map₂_rightUnitor := fun {x y} _ => by
        change false = Bool.xor false (Bool.xor false (triVal a b (simplexCoord p x.as)
          (simplexCoord p y.as) (simplexCoord p y.as)))
        simp [triVal_right]
      map₂_associator := fun {x y z w} f g h => by
        change Bool.xor (triVal a b (simplexCoord p x.as) (simplexCoord p y.as) (simplexCoord p z.as))
          (Bool.xor (triVal a b (simplexCoord p x.as) (simplexCoord p z.as) (simplexCoord p w.as)) false) =
          Bool.xor false (Bool.xor (triVal a b (simplexCoord p y.as) (simplexCoord p z.as) (simplexCoord p w.as))
            (triVal a b (simplexCoord p x.as) (simplexCoord p y.as) (simplexCoord p w.as)))
        simp only [Bool.xor_false, Bool.false_xor]
        have hxy1 : (simplexCoord p x.as).1 ≤ (simplexCoord p y.as).1 := leOfHom (p.1.map f).as
        have hxy2 : (simplexCoord p x.as).2 ≤ (simplexCoord p y.as).2 :=
          (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone (leOfHom f.as)
        have hyz1 : (simplexCoord p y.as).1 ≤ (simplexCoord p z.as).1 := leOfHom (p.1.map g).as
        have hyz2 : (simplexCoord p y.as).2 ≤ (simplexCoord p z.as).2 :=
          (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone (leOfHom g.as)
        have hzw1 : (simplexCoord p z.as).1 ≤ (simplexCoord p w.as).1 := leOfHom (p.1.map h).as
        have hzw2 : (simplexCoord p z.as).2 ≤ (simplexCoord p w.as).2 :=
          (SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone (leOfHom h.as)
        exact triVal_cocycle a b _ _ _ _ hxy1 hxy2 hyz1 hyz2 hzw1 hzw2 }

/-- The morphism of simplicial sets `N^D(ArrowCat) ⊗ Δ[1] ⟶ N^D(B2Z2)` associated to `(a, b)`. -/
def lhsMap (a b : Bool) : duskinNerve ArrowCat ⊗ Δ[1] ⟶ duskinNerve B2Z2 where
  app _ := TypeCat.ofHom (lhsSimplex a b)
  naturality _ _ f := by
    ext p
    change lhsSimplex a b ((duskinNerve ArrowCat ⊗ Δ[1]).map f p) =
      (simplexToULax f.unop).comp (lhsSimplex a b p)
    refine StrictlyUnitaryLaxFunctor.ext rfl ?_ ?_ ?_ ?_
    · apply heq_of_eq; funext _ _ _; rfl
    · apply heq_of_eq; funext _ _ _ _ _; rfl
    · apply heq_of_eq; funext _; rfl
    · apply heq_of_eq
      funext x y z u v
      change triVal a b _ _ _ = Bool.xor (triVal a b _ _ _) false
      rw [Bool.xor_false]
      rfl

/-- Monotone map `[2] → [1]` sending `0 ↦ 0, 1 ↦ 0, 2 ↦ 1`. -/
def mono001 : (⦋2⦌ : SimplexCategory) ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => if i = 2 then 1 else 0, by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Monotone map `[2] → [1]` sending `0 ↦ 0, 1 ↦ 1, 2 ↦ 1`. -/
def mono011 : (⦋2⦌ : SimplexCategory) ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => if i = 0 then 0 else 1, by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all⟩

lemma lhsMap_injective : Function.Injective (fun ab : Bool × Bool => lhsMap ab.1 ab.2) := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have ha : a₁ = a₂ := by
    let pUpper : (duskinNerve ArrowCat ⊗ Δ[1]).obj (op ⦋2⦌) :=
      (simplexToULax mono001, SSet.stdSimplex.objEquiv.symm mono011)
    have hp := congrArg (fun φ : duskinNerve ArrowCat ⊗ Δ[1] ⟶ duskinNerve B2Z2 =>
      (φ.app (op ⦋2⦌)) pUpper) h
    have hmc := congrArg (fun F : (duskinNerve B2Z2).obj (op ⦋2⦌) =>
      toBool (F.mapComp
        (Discrete.mk (homOfLE (by decide : (0 : Fin 3) ≤ 1)) :
          (LocallyDiscrete.mk (0 : Fin 3)) ⟶ LocallyDiscrete.mk 1)
        (Discrete.mk (homOfLE (by decide : (1 : Fin 3) ≤ 2)) :
          (LocallyDiscrete.mk (1 : Fin 3)) ⟶ LocallyDiscrete.mk 2))) hp
    change triVal a₁ b₁ (simplexCoord pUpper 0) (simplexCoord pUpper 1) (simplexCoord pUpper 2) =
      triVal a₂ b₂ (simplexCoord pUpper 0) (simplexCoord pUpper 1) (simplexCoord pUpper 2) at hmc
    have hc0 : simplexCoord pUpper 0 = (0, 0) := by
      simp [pUpper, simplexCoord, simplexToULax, mono001, mono011]; exact ⟨rfl, rfl⟩
    have hc1 : simplexCoord pUpper 1 = (0, 1) := by
      simp [pUpper, simplexCoord, simplexToULax, mono001, mono011]; exact ⟨rfl, rfl⟩
    have hc2 : simplexCoord pUpper 2 = (1, 1) := by
      simp [pUpper, simplexCoord, simplexToULax, mono001, mono011]; exact ⟨rfl, rfl⟩
    rw [hc0, hc1, hc2] at hmc
    simpa [triVal] using hmc
  have hb : b₁ = b₂ := by
    let pLower : (duskinNerve ArrowCat ⊗ Δ[1]).obj (op ⦋2⦌) :=
      (simplexToULax mono011, SSet.stdSimplex.objEquiv.symm mono001)
    have hp := congrArg (fun φ : duskinNerve ArrowCat ⊗ Δ[1] ⟶ duskinNerve B2Z2 =>
      (φ.app (op ⦋2⦌)) pLower) h
    have hmc := congrArg (fun F : (duskinNerve B2Z2).obj (op ⦋2⦌) =>
      toBool (F.mapComp
        (Discrete.mk (homOfLE (by decide : (0 : Fin 3) ≤ 1)) :
          (LocallyDiscrete.mk (0 : Fin 3)) ⟶ LocallyDiscrete.mk 1)
        (Discrete.mk (homOfLE (by decide : (1 : Fin 3) ≤ 2)) :
          (LocallyDiscrete.mk (1 : Fin 3)) ⟶ LocallyDiscrete.mk 2))) hp
    change triVal a₁ b₁ (simplexCoord pLower 0) (simplexCoord pLower 1) (simplexCoord pLower 2) =
      triVal a₂ b₂ (simplexCoord pLower 0) (simplexCoord pLower 1) (simplexCoord pLower 2) at hmc
    have hc0 : simplexCoord pLower 0 = (0, 0) := by
      simp [pLower, simplexCoord, simplexToULax, mono001, mono011]; exact ⟨rfl, rfl⟩
    have hc1 : simplexCoord pLower 1 = (1, 0) := by
      simp [pLower, simplexCoord, simplexToULax, mono001, mono011]; exact ⟨rfl, rfl⟩
    have hc2 : simplexCoord pLower 2 = (1, 1) := by
      simp [pLower, simplexCoord, simplexToULax, mono001, mono011]; exact ⟨rfl, rfl⟩
    rw [hc0, hc1, hc2] at hmc
    simpa [triVal] using hmc
  exact Prod.ext ha hb

/-- Equivalence between `Hom_SSet(N^D(ArrowCat) ⊗ Δ[1], N^D(B2Z2))` and the `1`-simplices of
`(ihom (N^D(ArrowCat))).obj (N^D(B2Z2))`. -/
noncomputable def lhsEquiv :
    (duskinNerve ArrowCat ⊗ Δ[1] ⟶ duskinNerve B2Z2) ≃
      ((ihom (duskinNerve ArrowCat)).obj (duskinNerve B2Z2)).obj (op ⦋1⦌) :=
  ((ihom.adjunction (duskinNerve ArrowCat)).homEquiv Δ[1] (duskinNerve B2Z2)).trans
    SSet.yonedaEquiv

lemma no_iso :
    ¬ Nonempty ((ihom (duskinNerve ArrowCat)).obj (duskinNerve B2Z2) ≅
      duskinNerve (FunULax ArrowCat B2Z2)) := by
  rintro ⟨e⟩
  let f : Bool × Bool → Bool := fun ab =>
    rhsProj ((e.hom.app (op ⦋1⦌)) (lhsEquiv (lhsMap ab.1 ab.2)))
  have hf : Function.Injective f := by
    intro x y hxy
    have h1 := rhsProj_injective hxy
    have h2 : lhsEquiv (lhsMap x.1 x.2) = lhsEquiv (lhsMap y.1 y.2) := by
      have hinv := congrArg (e.inv.app (op ⦋1⦌)) h1
      simpa [← CategoryTheory.comp_apply] using hinv
    exact lhsMap_injective (lhsEquiv.injective h2)
  have hcard := Fintype.card_le_of_injective f hf
  simp at hcard

end MO490325Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_490325.main) := by
  intro h
  exact MO490325Disproof.no_iso (h MO490325Disproof.ArrowCat MO490325Disproof.B2Z2)
