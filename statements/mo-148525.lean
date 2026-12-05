import Mathlib

/-!
# Indization of a sequential colimit along an adjoint endofunctor

Source: https://mathoverflow.net/questions/148525

The question (MathOverflow 148525) asks for a proof of the equivalence
  Ind(colim {C ->[F] C ->[F] C -> ...}) ≃ lim {Ind(C) <-[Ind G] Ind(C) <-[Ind G] ...}
where `F ⊣ G` is an adjunction of endofunctors on a category `C`, and `Ind` denotes the
indization of a category.

What is stated: the positive answer for every small category `C` and adjunction `F ⊣ G` of
endofunctors `F G : C ⥤ C`: the category `Ind (Telescope C F)` of ind-objects of the sequential
colimit category `C ->[F] C ->[F] ...` is equivalent to the sequential inverse-limit category
`LimInd C G` of `... ->[Ind G] Ind C ->[Ind G] Ind C`.

Reading choices:
* `C` is a small category (`C : Type`, `[SmallCategory C]`) so `Ind C` (`CategoryTheory.Ind C`)
  and `CostructuredArrow yoneda` sit cleanly in Mathlib's `Ind` API.
* `Telescope C F` is the explicit sequential colimit category of `C ->[F] C ->[F] ...`: objects
  are pairs `(n, x)` (`n : ℕ`, `x : C`), and morphisms `(n, x) ⟶ (m, y)` are equivalence classes
  of morphisms `F^{k - n}(x) ⟶ F^{k - m}(y)` for `k ≥ max n m` modulo shifting by `F`.
* `indMap G : Ind C ⥤ Ind D` is the functor on ind-objects induced by `G : C ⥤ D` via the left
  Kan extension `G.op.lan` along the Yoneda embedding.
* `LimInd C G` is the 2-categorical (homotopy-coherent / pseudo) sequential inverse limit of
  `Ind C <-[indMap G] Ind C <-[indMap G] ...`: objects are sequences `obj : ℕ → Ind C` equipped
  with transition isomorphisms `(indMap G).obj (obj (n + 1)) ≅ obj n`, and morphisms are
  compatible families `app : ∀ n, X.obj n ⟶ Y.obj n`.
-/

namespace OMA.S_mo_148525

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

/-- The functor `Ind C ⥤ Ind D` induced by `G : C ⥤ D` via left Kan extension along the Yoneda
embedding. -/
noncomputable def indMap {C D : Type} [SmallCategory C] [SmallCategory D] (G : C ⥤ D) :
    Ind C ⥤ Ind D :=
  ObjectProperty.lift (IsIndObject (C := D)) (Ind.inclusion C ⋙ G.op.lan) (fun X => by
    let P := X.isIndObject_inclusion_obj.presentation
    have : PreservesColimits G.op.lan :=
      (G.op.lanAdjunction (Type)).leftAdjoint_preservesColimits
    let uyC := uliftYonedaIsoYoneda.{0, 0} (C := C)
    let uyD := uliftYonedaIsoYoneda.{0, 0} (C := D)
    let iso1 : (P.F ⋙ G) ⋙ yoneda ≅ P.F ⋙ G ⋙ uliftYoneda.{0, 0, 0} :=
      isoWhiskerLeft (P.F ⋙ G) uyD.symm
    let iso2 : P.F ⋙ G ⋙ uliftYoneda.{0, 0, 0} ≅ P.F ⋙ uliftYoneda.{0, 0, 0} ⋙ G.op.lan :=
      isoWhiskerLeft P.F (Presheaf.compULiftYonedaIsoULiftYonedaCompLan.{0, 0, 0, 0, 0} G)
    let iso3 : P.F ⋙ uliftYoneda.{0, 0, 0} ⋙ G.op.lan ≅ (P.F ⋙ yoneda) ⋙ G.op.lan :=
      isoWhiskerLeft P.F (isoWhiskerRight uyC G.op.lan)
    let iso : (P.F ⋙ G) ⋙ yoneda ≅ (P.F ⋙ yoneda) ⋙ G.op.lan := iso1 ≪≫ iso2 ≪≫ iso3
    let c : Cocone ((P.F ⋙ G) ⋙ yoneda) :=
      { pt := G.op.lan.obj ((Ind.inclusion C).obj X)
        ι := iso.hom ≫ (G.op.lan.mapCocone P.cocone).ι }
    have hc : IsColimit c :=
      (IsColimit.precomposeHomEquiv iso (G.op.lan.mapCocone P.cocone)).symm
        (isColimitOfPreserves G.op.lan P.coconeIsColimit)
    exact IsIndObject.mk (IndObjectPresentation.ofCocone c hc)) ⋙ (Ind.equivalence D).inverse

/-- Objects of the sequential colimit category `colim (C ->[F] C ->[F] ...)`. -/
structure Telescope (C : Type) [Category C] (F : C ⥤ C) : Type where
  level : ℕ
  obj : C

/-- Iterated object action of an endofunctor `F : C ⥤ C`. -/
def iterObj {C : Type} [Category C] (F : C ⥤ C) : ℕ → C → C
  | 0, x => x
  | n + 1, x => F.obj (iterObj F n x)

/-- Shift a morphism `iterObj F a x ⟶ iterObj F b y` by `d` applications of `F`. -/
def shiftBy {C : Type} [Category C] (F : C ⥤ C) {a b : ℕ} :
    ∀ (d : ℕ) {x y : C}, (iterObj F a x ⟶ iterObj F b y) →
      (iterObj F (a + d) x ⟶ iterObj F (b + d) y)
  | 0, _, _, f => f
  | d + 1, _, _, f => F.map (shiftBy F d f)

/-- Shift a telescope pre-morphism from level `k` to level `k' ≥ k`. -/
def shiftHom {C : Type} [Category C] (F : C ⥤ C) {n m k k' : ℕ}
    (hn : n ≤ k) (hm : m ≤ k) (hk : k ≤ k') {x y : C}
    (f : iterObj F (k - n) x ⟶ iterObj F (k - m) y) :
    iterObj F (k' - n) x ⟶ iterObj F (k' - m) y :=
  eqToHom (congrArg (fun t => iterObj F t x) (show k' - n = (k - n) + (k' - k) by omega)) ≫
    shiftBy F (k' - k) f ≫
    eqToHom (congrArg (fun t => iterObj F t y) (show (k - m) + (k' - k) = k' - m by omega))

/-- Pre-morphisms in `Telescope C F`, witnessed at a common level `k ≥ max a.level b.level`. -/
structure TelescopePreHom {C : Type} [Category C] (F : C ⥤ C) (a b : Telescope C F) : Type where
  k : ℕ
  ha : a.level ≤ k
  hb : b.level ≤ k
  hom : iterObj F (k - a.level) a.obj ⟶ iterObj F (k - b.level) b.obj

/-- Equivalence relation identifying pre-morphisms that agree after shifting to a higher level. -/
def telescopeSetoid {C : Type} [Category C] (F : C ⥤ C) (a b : Telescope C F) :
    Setoid (TelescopePreHom F a b) where
  r p q := ∃ (k : ℕ) (hp : p.k ≤ k) (hq : q.k ≤ k),
    shiftHom F p.ha p.hb hp p.hom = shiftHom F q.ha q.hb hq q.hom
  iseqv :=
    have hby_id : ∀ (d a : ℕ) (x : C),
        shiftBy F (a := a) (b := a) d (𝟙 (iterObj F a x)) = 𝟙 (iterObj F (a + d) x) := by
      intro d a x; induction d with
      | zero => rfl
      | succ d ih => dsimp [shiftBy]; rw [ih, F.map_id]; rfl
    have hby_comp : ∀ (d a b c : ℕ) {x y z : C}
        (f : iterObj F a x ⟶ iterObj F b y) (g : iterObj F b y ⟶ iterObj F c z),
        shiftBy F d (f ≫ g) = shiftBy F d f ≫ shiftBy F d g := by
      intro d a b c; induction d with
      | zero => intros; rfl
      | succ d ih => intro _ _ _ f g; dsimp [shiftBy]; rw [ih, F.map_comp]; rfl
    have hby_eqToHom : ∀ (d a a' : ℕ) (ha : a = a') (x : C),
        shiftBy F d (eqToHom (congrArg (fun t => iterObj F t x) ha)) =
          eqToHom (congrArg (fun t => iterObj F t x) (congrArg (· + d) ha)) := by
      intro d a a' ha x; subst ha; exact hby_id d a x
    have hby_cast : ∀ {a b d₁ d₂ : ℕ} (hd : d₁ = d₂) {x y : C}
        (f : iterObj F a x ⟶ iterObj F b y),
        shiftBy F d₁ f =
          eqToHom (congrArg (fun t => iterObj F t x) (congrArg (a + ·) hd)) ≫
            shiftBy F d₂ f ≫
            eqToHom (congrArg (fun t => iterObj F t y) (congrArg (b + ·) hd.symm)) := by
      intro a b d₁ d₂ hd x y f; subst hd; simp
    have hby_add : ∀ (d₁ d₂ a b : ℕ) {x y : C} (f : iterObj F a x ⟶ iterObj F b y),
        shiftBy F d₂ (shiftBy F d₁ f) =
          eqToHom (congrArg (fun t => iterObj F t x) (Nat.add_assoc a d₁ d₂)) ≫
            shiftBy F (d₁ + d₂) f ≫
            eqToHom (congrArg (fun t => iterObj F t y) (Nat.add_assoc b d₁ d₂).symm) := by
      intro d₁ d₂ a b; induction d₂ with
      | zero => intros; simp [shiftBy]
      | succ d₂ ih =>
        intro x y f
        dsimp [shiftBy]
        rw [ih, F.map_comp, F.map_comp, eqToHom_map, eqToHom_map]
        rfl
    have hshift_trans : ∀ {n m k₁ k₂ k₃ : ℕ} (hn : n ≤ k₁) (hm : m ≤ k₁)
        (h12 : k₁ ≤ k₂) (h23 : k₂ ≤ k₃) {x y : C}
        (f : iterObj F (k₁ - n) x ⟶ iterObj F (k₁ - m) y),
        shiftHom F (hn.trans h12) (hm.trans h12) h23 (shiftHom F hn hm h12 f) =
          shiftHom F hn hm (h12.trans h23) f := by
      intro n m k₁ k₂ k₃ hn hm h12 h23 x y f
      dsimp [shiftHom]
      rw [hby_comp, hby_comp,
          hby_eqToHom (k₃ - k₂) (k₂ - n) (k₁ - n + (k₂ - k₁)) (by omega) x,
          hby_eqToHom (k₃ - k₂) (k₁ - m + (k₂ - k₁)) (k₂ - m) (by omega) y,
          hby_add,
          hby_cast (show (k₂ - k₁) + (k₃ - k₂) = k₃ - k₁ by omega)]
      simp only [eqToHom_trans_assoc, Category.assoc, eqToHom_trans]
    ⟨fun p => ⟨p.k, le_rfl, le_rfl, rfl⟩,
     fun ⟨k, hp, hq, h⟩ => ⟨k, hq, hp, h.symm⟩,
     fun {p q r} ⟨k₁, hp, hq1, h1⟩ ⟨k₂, hq2, hr, h2⟩ => by
       refine ⟨max k₁ k₂, hp.trans (le_max_left _ _), hr.trans (le_max_right _ _), ?_⟩
       rw [← hshift_trans p.ha p.hb hp (le_max_left _ _), h1,
           hshift_trans q.ha q.hb hq1 (le_max_left _ _),
           ← hshift_trans q.ha q.hb hq2 (le_max_right _ _), h2,
           hshift_trans r.ha r.hb hr (le_max_right _ _)]⟩

/-- Category instance on `Telescope C F`. -/
instance {C : Type} [SmallCategory C] (F : C ⥤ C) : SmallCategory (Telescope C F) where
  Hom a b := Quotient (telescopeSetoid F a b)
  id a := ⟦⟨a.level, le_rfl, le_rfl, 𝟙 _⟩⟧
  comp {a b c} := Quotient.lift₂
    (fun p q => ⟦⟨max p.k q.k, p.ha.trans (le_max_left _ _), q.hb.trans (le_max_right _ _),
      shiftHom F p.ha p.hb (le_max_left _ _) p.hom ≫
        shiftHom F q.ha q.hb (le_max_right _ _) q.hom⟩⟧)
    (fun p₁ q₁ p₂ q₂ ⟨kp, hp1, hp2, hp⟩ ⟨kq, hq1, hq2, hq⟩ => by
      apply Quotient.sound
      have hby_comp : ∀ (d x y z : ℕ) {u v w : C}
          (f : iterObj F x u ⟶ iterObj F y v) (g : iterObj F y v ⟶ iterObj F z w),
          shiftBy F d (f ≫ g) = shiftBy F d f ≫ shiftBy F d g := by
        intro d; induction d with
        | zero => intros; rfl
        | succ d ih => intro _ _ _ _ _ _ f g; dsimp [shiftBy]; rw [ih, F.map_comp]; rfl
      have hshift_comp : ∀ {n m l k k' : ℕ} (hn : n ≤ k) (hm : m ≤ k) (hl : l ≤ k) (hk : k ≤ k')
          {u v w : C} (f : iterObj F (k - n) u ⟶ iterObj F (k - m) v)
          (g : iterObj F (k - m) v ⟶ iterObj F (k - l) w),
          shiftHom F hn hl hk (f ≫ g) = shiftHom F hn hm hk f ≫ shiftHom F hm hl hk g := by
        intro n m l k k' hn hm hl hk u v w f g
        dsimp [shiftHom]
        rw [hby_comp]
        simp
      have hby_id : ∀ (d x : ℕ) (u : C),
          shiftBy F (a := x) (b := x) d (𝟙 (iterObj F x u)) = 𝟙 (iterObj F (x + d) u) := by
        intro d x u; induction d with
        | zero => rfl
        | succ d ih => dsimp [shiftBy]; rw [ih, F.map_id]; rfl
      have hby_eqToHom : ∀ (d x x' : ℕ) (hx : x = x') (u : C),
          shiftBy F d (eqToHom (congrArg (fun t => iterObj F t u) hx)) =
            eqToHom (congrArg (fun t => iterObj F t u) (congrArg (· + d) hx)) := by
        intro d x x' hx u; subst hx; exact hby_id d x u
      have hby_cast : ∀ {x y d₁ d₂ : ℕ} (hd : d₁ = d₂) {u v : C}
          (f : iterObj F x u ⟶ iterObj F y v),
          shiftBy F d₁ f =
            eqToHom (congrArg (fun t => iterObj F t u) (congrArg (x + ·) hd)) ≫
              shiftBy F d₂ f ≫
              eqToHom (congrArg (fun t => iterObj F t v) (congrArg (y + ·) hd.symm)) := by
        intro x y d₁ d₂ hd u v f; subst hd; simp
      have hby_add : ∀ (d₁ d₂ x y : ℕ) {u v : C} (f : iterObj F x u ⟶ iterObj F y v),
          shiftBy F d₂ (shiftBy F d₁ f) =
            eqToHom (congrArg (fun t => iterObj F t u) (Nat.add_assoc x d₁ d₂)) ≫
              shiftBy F (d₁ + d₂) f ≫
              eqToHom (congrArg (fun t => iterObj F t v) (Nat.add_assoc y d₁ d₂).symm) := by
        intro d₁ d₂ x y; induction d₂ with
        | zero => intros; simp [shiftBy]
        | succ d₂ ih =>
          intro u v f; dsimp [shiftBy]
          rw [ih, F.map_comp, F.map_comp, eqToHom_map, eqToHom_map]
          rfl
      have hshift_trans : ∀ {n m k₁ k₂ k₃ : ℕ} (hn : n ≤ k₁) (hm : m ≤ k₁)
          (h12 : k₁ ≤ k₂) (h23 : k₂ ≤ k₃) {u v : C}
          (f : iterObj F (k₁ - n) u ⟶ iterObj F (k₁ - m) v),
          shiftHom F (hn.trans h12) (hm.trans h12) h23 (shiftHom F hn hm h12 f) =
            shiftHom F hn hm (h12.trans h23) f := by
        intro n m k₁ k₂ k₃ hn hm h12 h23 u v f; dsimp [shiftHom]
        rw [hby_comp, hby_comp,
            hby_eqToHom (k₃ - k₂) (k₂ - n) (k₁ - n + (k₂ - k₁)) (by omega) u,
            hby_eqToHom (k₃ - k₂) (k₁ - m + (k₂ - k₁)) (k₂ - m) (by omega) v,
            hby_add,
            hby_cast (show (k₂ - k₁) + (k₃ - k₂) = k₃ - k₁ by omega)]
        simp only [eqToHom_trans_assoc, Category.assoc, eqToHom_trans]
      let K := max (max p₁.k q₁.k) (max (max p₂.k q₂.k) (max kp kq))
      have hK1 : max p₁.k q₁.k ≤ K := le_max_left _ _
      have hK2 : max p₂.k q₂.k ≤ K := (le_max_left _ _).trans (le_max_right _ _)
      have hKp : kp ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hKq : kq ≤ K := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      refine ⟨K, hK1, hK2, ?_⟩
      rw [hshift_comp _ (p₁.hb.trans (le_max_left _ _)) _ hK1,
          hshift_comp _ (p₂.hb.trans (le_max_left _ _)) _ hK2,
          hshift_trans p₁.ha p₁.hb (le_max_left _ _) hK1,
          hshift_trans q₁.ha q₁.hb (le_max_right _ _) hK1,
          hshift_trans p₂.ha p₂.hb (le_max_left _ _) hK2,
          hshift_trans q₂.ha q₂.hb (le_max_right _ _) hK2,
          ← hshift_trans p₁.ha p₁.hb hp1 hKp, hp, hshift_trans p₂.ha p₂.hb hp2 hKp,
          ← hshift_trans q₁.ha q₁.hb hq1 hKq, hq, hshift_trans q₂.ha q₂.hb hq2 hKq])
  id_comp := by
    rintro a b ⟨p⟩
    apply Quotient.sound
    have hshift_id : ∀ {n k k' : ℕ} (hn : n ≤ k) (hk : k ≤ k') (u : C),
        shiftHom F hn hn hk (𝟙 (iterObj F (k - n) u)) = 𝟙 (iterObj F (k' - n) u) := by
      intro n k k' hn hk u
      have hby_id : ∀ (d x : ℕ) (z : C),
          shiftBy F (a := x) (b := x) d (𝟙 (iterObj F x z)) = 𝟙 (iterObj F (x + d) z) := by
        intro d x z; induction d with
        | zero => rfl
        | succ d ih => dsimp [shiftBy]; rw [ih, F.map_id]; rfl
      dsimp [shiftHom]; rw [hby_id]; simp
    have hshift_refl : ∀ {n m k : ℕ} (hn : n ≤ k) (hm : m ≤ k) {u v : C}
        (f : iterObj F (k - n) u ⟶ iterObj F (k - m) v),
        shiftHom F hn hm le_rfl f = f := by
      intro n m k hn hm u v f
      have hk0 : ∀ {d : ℕ} (hd : d = 0) {a b : ℕ} {u' v' : C}
          (g : iterObj F a u' ⟶ iterObj F b v'),
          shiftBy F d g = eqToHom (by subst hd; rfl) ≫ g ≫ eqToHom (by subst hd; rfl) := by
        intro d hd a b u' v' g; subst hd; simp [shiftBy]
      dsimp [shiftHom]
      rw [hk0 (Nat.sub_self k)]
      simp
    refine ⟨max a.level p.k, le_rfl, le_max_right _ _, ?_⟩
    rw [hshift_refl, hshift_id, Category.id_comp]
  comp_id := by
    rintro a b ⟨p⟩
    apply Quotient.sound
    have hshift_id : ∀ {n k k' : ℕ} (hn : n ≤ k) (hk : k ≤ k') (u : C),
        shiftHom F hn hn hk (𝟙 (iterObj F (k - n) u)) = 𝟙 (iterObj F (k' - n) u) := by
      intro n k k' hn hk u
      have hby_id : ∀ (d x : ℕ) (z : C),
          shiftBy F (a := x) (b := x) d (𝟙 (iterObj F x z)) = 𝟙 (iterObj F (x + d) z) := by
        intro d x z; induction d with
        | zero => rfl
        | succ d ih => dsimp [shiftBy]; rw [ih, F.map_id]; rfl
      dsimp [shiftHom]; rw [hby_id]; simp
    have hshift_refl : ∀ {n m k : ℕ} (hn : n ≤ k) (hm : m ≤ k) {u v : C}
        (f : iterObj F (k - n) u ⟶ iterObj F (k - m) v),
        shiftHom F hn hm le_rfl f = f := by
      intro n m k hn hm u v f
      have hk0 : ∀ {d : ℕ} (hd : d = 0) {a b : ℕ} {u' v' : C}
          (g : iterObj F a u' ⟶ iterObj F b v'),
          shiftBy F d g = eqToHom (by subst hd; rfl) ≫ g ≫ eqToHom (by subst hd; rfl) := by
        intro d hd a b u' v' g; subst hd; simp [shiftBy]
      dsimp [shiftHom]
      rw [hk0 (Nat.sub_self k)]
      simp
    refine ⟨max p.k b.level, le_rfl, le_max_left _ _, ?_⟩
    rw [hshift_refl, hshift_id, Category.comp_id]
  assoc := by
    rintro a b c d ⟨p⟩ ⟨q⟩ ⟨r⟩
    apply Quotient.sound
    have hby_comp : ∀ (d x y z : ℕ) {u v w : C}
        (f : iterObj F x u ⟶ iterObj F y v) (g : iterObj F y v ⟶ iterObj F z w),
        shiftBy F d (f ≫ g) = shiftBy F d f ≫ shiftBy F d g := by
      intro d; induction d with
      | zero => intros; rfl
      | succ d ih => intro _ _ _ _ _ _ f g; dsimp [shiftBy]; rw [ih, F.map_comp]; rfl
    have hshift_comp : ∀ {n m l k k' : ℕ} (hn : n ≤ k) (hm : m ≤ k) (hl : l ≤ k) (hk : k ≤ k')
        {u v w : C} (f : iterObj F (k - n) u ⟶ iterObj F (k - m) v)
        (g : iterObj F (k - m) v ⟶ iterObj F (k - l) w),
        shiftHom F hn hl hk (f ≫ g) = shiftHom F hn hm hk f ≫ shiftHom F hm hl hk g := by
      intro n m l k k' hn hm hl hk u v w f g
      dsimp [shiftHom]; rw [hby_comp]; simp
    have hby_id : ∀ (d x : ℕ) (u : C),
        shiftBy F (a := x) (b := x) d (𝟙 (iterObj F x u)) = 𝟙 (iterObj F (x + d) u) := by
      intro d x u; induction d with
      | zero => rfl
      | succ d ih => dsimp [shiftBy]; rw [ih, F.map_id]; rfl
    have hby_eqToHom : ∀ (d x x' : ℕ) (hx : x = x') (u : C),
        shiftBy F d (eqToHom (congrArg (fun t => iterObj F t u) hx)) =
          eqToHom (congrArg (fun t => iterObj F t u) (congrArg (· + d) hx)) := by
      intro d x x' hx u; subst hx; exact hby_id d x u
    have hby_cast : ∀ {x y d₁ d₂ : ℕ} (hd : d₁ = d₂) {u v : C}
        (f : iterObj F x u ⟶ iterObj F y v),
        shiftBy F d₁ f =
          eqToHom (congrArg (fun t => iterObj F t u) (congrArg (x + ·) hd)) ≫
            shiftBy F d₂ f ≫
            eqToHom (congrArg (fun t => iterObj F t v) (congrArg (y + ·) hd.symm)) := by
      intro x y d₁ d₂ hd u v f; subst hd; simp
    have hby_add : ∀ (d₁ d₂ x y : ℕ) {u v : C} (f : iterObj F x u ⟶ iterObj F y v),
        shiftBy F d₂ (shiftBy F d₁ f) =
          eqToHom (congrArg (fun t => iterObj F t u) (Nat.add_assoc x d₁ d₂)) ≫
            shiftBy F (d₁ + d₂) f ≫
            eqToHom (congrArg (fun t => iterObj F t v) (Nat.add_assoc y d₁ d₂).symm) := by
      intro d₁ d₂ x y; induction d₂ with
      | zero => intros; simp [shiftBy]
      | succ d₂ ih =>
        intro u v f; dsimp [shiftBy]
        rw [ih, F.map_comp, F.map_comp, eqToHom_map, eqToHom_map]
        rfl
    have hshift_trans : ∀ {n m k₁ k₂ k₃ : ℕ} (hn : n ≤ k₁) (hm : m ≤ k₁)
        (h12 : k₁ ≤ k₂) (h23 : k₂ ≤ k₃) {u v : C}
        (f : iterObj F (k₁ - n) u ⟶ iterObj F (k₁ - m) v),
        shiftHom F (hn.trans h12) (hm.trans h12) h23 (shiftHom F hn hm h12 f) =
          shiftHom F hn hm (h12.trans h23) f := by
      intro n m k₁ k₂ k₃ hn hm h12 h23 u v f; dsimp [shiftHom]
      rw [hby_comp, hby_comp,
          hby_eqToHom (k₃ - k₂) (k₂ - n) (k₁ - n + (k₂ - k₁)) (by omega) u,
          hby_eqToHom (k₃ - k₂) (k₁ - m + (k₂ - k₁)) (k₂ - m) (by omega) v,
          hby_add,
          hby_cast (show (k₂ - k₁) + (k₃ - k₂) = k₃ - k₁ by omega)]
      simp only [eqToHom_trans_assoc, Category.assoc, eqToHom_trans]
    let K := max (max p.k q.k) r.k
    refine ⟨K, le_rfl, le_of_eq (Nat.max_assoc p.k q.k r.k).symm, ?_⟩
    dsimp only
    rw [hshift_comp _ (r.ha.trans (le_max_right _ _)) _ le_rfl,
        hshift_comp _ (p.hb.trans (le_max_left _ _)) _ (le_of_eq (Nat.max_assoc p.k q.k r.k).symm)]
    rw [hshift_trans (p.ha.trans (le_max_left _ _)) (q.hb.trans (le_max_right _ _))
          (le_max_left (max p.k q.k) r.k) le_rfl,
        hshift_trans (q.ha.trans (le_max_left _ _)) (r.hb.trans (le_max_right _ _))
          (le_max_right p.k (max q.k r.k)) (le_of_eq (Nat.max_assoc p.k q.k r.k).symm)]
    rw [hshift_comp _ (p.hb.trans (le_max_left _ _)) _
          ((le_max_left (max p.k q.k) r.k).trans le_rfl),
        hshift_comp _ (r.ha.trans (le_max_right _ _)) _
          ((le_max_right p.k (max q.k r.k)).trans (le_of_eq (Nat.max_assoc p.k q.k r.k).symm))]
    rw [hshift_trans p.ha p.hb (le_max_left _ _),
        hshift_trans q.ha q.hb (le_max_right _ _),
        hshift_trans q.ha q.hb (le_max_left _ _),
        hshift_trans r.ha r.hb (le_max_right _ _),
        hshift_trans r.ha r.hb (le_max_right _ _),
        hshift_trans p.ha p.hb (le_max_left _ _)]
    simp only [Category.assoc]

/-- Objects of the sequential inverse-limit category `lim (Ind C <-[indMap G] Ind C <- ...)`. -/
structure LimInd (C : Type) [SmallCategory C] (G : C ⥤ C) : Type 1 where
  obj : ℕ → Ind C
  iso : ∀ n, (indMap G).obj (obj (n + 1)) ≅ obj n

/-- Morphisms in `LimInd C G`. -/
structure LimIndHom {C : Type} [SmallCategory C] (G : C ⥤ C) (X Y : LimInd C G) : Type where
  app : ∀ n, X.obj n ⟶ Y.obj n
  naturality : ∀ n, (indMap G).map (app (n + 1)) ≫ (Y.iso n).hom = (X.iso n).hom ≫ app n

/-- Category instance on `LimInd C G`. -/
noncomputable instance {C : Type} [SmallCategory C] (G : C ⥤ C) : Category.{0} (LimInd C G) where
  Hom := LimIndHom G
  id X :=
    { app := fun n => 𝟙 (X.obj n)
      naturality := fun n => by simp }
  comp f g :=
    { app := fun n => f.app n ≫ g.app n
      naturality := fun n => by
        rw [Functor.map_comp, Category.assoc, g.naturality, ← Category.assoc, f.naturality,
            Category.assoc] }

/-- MathOverflow 148525: for any small category `C` and adjunction `F ⊣ G` of endofunctors on `C`,
the indization of the sequential colimit of `(C, F)` is equivalent to the sequential inverse limit
of `(Ind C, Ind G)`. -/
theorem main : ∀ (C : Type) [SmallCategory C] (F G : C ⥤ C),
    Nonempty (F ⊣ G) → Nonempty (Ind (Telescope C F) ≌ LimInd C G) := by
  sorry

end OMA.S_mo_148525
