import OMAStatements.S_mo_80074

namespace SiteAux

open CategoryTheory Opposite OMA.S_mo_80074

inductive Obj
  | A | B | C | D

open Obj

def Hom : Obj → Obj → Type
  | B, C => Bool
  | A, _ | _, D | B, B | C, C => Unit
  | _, _ => Empty

def identity (X : Obj) : Hom X X := by
  cases X <;> exact ()

def compose {X Y Z : Obj} (f : Hom X Y) (g : Hom Y Z) : Hom X Z := by
  cases X <;> cases Y <;> cases Z <;>
    first | exact () | exact f | exact g | exact Empty.elim f | exact Empty.elim g

instance : SmallCategory Obj where
  Hom := Hom
  id := identity
  comp := compose
  id_comp := by
    intro X Y f
    cases X <;> cases Y <;> rfl
  comp_id := by
    intro X Y f
    cases X <;> cases Y <;> rfl
  assoc := by
    intro X Y Z W f g h
    cases X <;> cases Y <;> cases Z <;> cases W <;> first | rfl | exact Empty.elim f | exact Empty.elim g | exact Empty.elim h

def a : A ⟶ B := ()
def p : C ⟶ D := ()
def leftArrow : B ⟶ C := false
def rightArrow : B ⟶ C := true

def gen (b d : Bool) (X : Obj) : Σ Y, Y ⟶ X :=
  match X with
  | B => if b then ⟨A, a⟩ else ⟨B, 𝟙 B⟩
  | D => if d then ⟨C, p⟩ else ⟨D, 𝟙 D⟩
  | A => ⟨A, 𝟙 A⟩
  | C => ⟨C, 𝟙 C⟩

lemma gen_factor (b d : Bool) {X Y : Obj} (f : Y ⟶ X) :
    ∃ u : (gen b d Y).1 ⟶ (gen b d X).1,
      u ≫ (gen b d X).2 = (gen b d Y).2 ≫ f := by
  cases X <;> cases Y <;> cases b <;> cases d <;>
    first | exact ⟨f, rfl⟩ | exact ⟨(), rfl⟩ | exact ⟨false, rfl⟩

def site (b d : Bool) : GrothendieckTopology Obj where
  sieves X := {S | S (gen b d X).2}
  top_mem' _ := trivial
  pullback_stable' {X Y S} f h := by
    change S (gen b d X).2 at h
    change S ((gen b d Y).2 ≫ f)
    obtain ⟨u, hu⟩ := gen_factor b d f
    exact hu ▸ S.downward_closed h u
  transitive' {X S} h R hR := by
    change S (gen b d X).2 at h
    have he := hR h
    change R ((gen b d (gen b d X).1).2 ≫ (gen b d X).2) at he
    change R (gen b d X).2
    cases X <;> cases b <;> cases d <;> exact he

abbrev J₁ := site false true
abbrev J₂ := site true false
abbrev J₃ := site true true

lemma id_implies {X Y : Obj} (S : Sieve X) (h : S (𝟙 X)) (f : Y ⟶ X) : S f := by
  rw [Sieve.id_mem_iff_eq_top.mp h]
  trivial

lemma cover_union {X : Obj} {S : Sieve X} : S ∈ J₃ X ↔ S ∈ J₁ X ∨ S ∈ J₂ X := by
  cases X
  · change S (𝟙 A) ↔ S (𝟙 A) ∨ S (𝟙 A)
    simp
  · change S a ↔ S (𝟙 B) ∨ S a
    exact ⟨Or.inr, fun h => h.elim (fun hid => id_implies S hid a) id⟩
  · change S (𝟙 C) ↔ S (𝟙 C) ∨ S (𝟙 C)
    simp
  · change S p ↔ S p ∨ S (𝟙 D)
    exact ⟨Or.inl, fun h => h.elim id (fun hid => id_implies S hid p)⟩

lemma join_eq : J₁ ⊔ J₂ = J₃ := by
  apply le_antisymm
  · apply sup_le
    · intro X S hS
      exact cover_union.mpr (Or.inl hS)
    · intro X S hS
      exact cover_union.mpr (Or.inr hS)
  · intro X S hS
    rcases cover_union.mp hS with h | h
    · exact le_sup_left (a := J₁) (b := J₂) X h
    · exact le_sup_right (a := J₁) (b := J₂) X h

lemma refinement (X : Obj) (S : Sieve X) (hS : S ∈ (J₁ ⊔ J₂) X) :
    TwoStage J₁ J₂ S := by
  rw [join_eq] at hS
  rcases cover_union.mp hS with h₁ | h₂
  · exact ⟨⊤, J₂.top_mem _, fun _ f _ => J₁.pullback_stable f h₁⟩
  · refine ⟨S, h₂, fun _ f hf => ?_⟩
    have he : S.pullback f = ⊤ := Sieve.id_mem_iff_eq_top.mp (by simpa using hf)
    rw [he]
    exact J₁.top_mem _

def fiber (T : Type) : Obj → Type
  | B => T
  | D => Empty
  | _ => Unit

def restr {T : Type} (h : Bool → T) {X Y : Obj} (f : X ⟶ Y) : fiber T Y → fiber T X := by
  cases X <;> cases Y <;>
    first | exact fun _ => () | exact id | exact fun _ => h f | exact Empty.elim | exact Empty.elim f

lemma restr_id {T : Type} (h : Bool → T) (X : Obj) : restr h (𝟙 X) = id := by
  cases X <;> rfl

lemma restr_comp {T : Type} (h : Bool → T) {X Y Z : Obj} (f : X ⟶ Y) (g : Y ⟶ Z) :
    restr h (f ≫ g) = restr h f ∘ restr h g := by
  cases X <;> cases Y <;> cases Z <;> first | rfl | exact Empty.elim f | exact Empty.elim g | (funext x; exact Empty.elim x)

def presheaf {T : Type} (h : Bool → T) : Objᵒᵖ ⥤ Type where
  obj X := fiber T X.unop
  map f := TypeCat.ofHom (restr h f.unop)
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro x
    exact congrFun (restr_id h X.unop) x
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    exact congrFun (restr_comp h g.unop f.unop) x

abbrev F := presheaf (id : Bool → Bool)
abbrev G := presheaf (fun _ : Bool => ())

def collapseFun (X : Obj) : fiber Bool X → fiber Unit X := by
  cases X <;> first | exact fun _ => () | exact id

def collapse : F ⟶ G where
  app X := TypeCat.ofHom (collapseFun X.unop)
  naturality := by
    intro X Y f
    have hsub (Z : Obj) : Subsingleton (fiber Unit Z) := by
      cases Z <;> simp only [fiber] <;> infer_instance
    apply ConcreteCategory.hom_ext
    intro x
    exact (hsub Y.unop).elim _ _

lemma singleton_cover (b d : Bool) (X : Obj) :
    Sieve.generate (Presieve.singleton (gen b d X).2) ∈ site b d X := by
  change (Sieve.generate (Presieve.singleton (gen b d X).2)) (gen b d X).2
  exact ⟨_, 𝟙 _, _, .mk, Category.id_comp _⟩

lemma factor_or_endomorphism (b d : Bool) {X Y : Obj} (f : Y ⟶ X) :
    (∃ u : Y ⟶ (gen b d X).1, u ≫ (gen b d X).2 = f) ∨
      ∃ e : Y = X, (e ▸ f : X ⟶ X) = 𝟙 X := by
  cases X <;> cases Y <;> cases b <;> cases d <;>
    first | exact Or.inl ⟨f, rfl⟩ | exact Or.inl ⟨(), rfl⟩ | exact Or.inl ⟨false, rfl⟩
          | exact Or.inr ⟨rfl, Subsingleton.elim (α := Unit) _ _⟩

lemma site_isSheaf (b d : Bool) (P : Objᵒᵖ ⥤ Type) :
    Presheaf.IsSheaf (site b d) P ↔
      ∀ X, Presieve.IsSheafFor P (Presieve.singleton (gen b d X).2) := by
  rw [isSheaf_iff_isSheaf_of_type]
  constructor
  · intro H X
    apply (Presieve.isSheafFor_iff_generate (P := P) _).mpr
    exact H _ (singleton_cover b d X)
  · intro H X S hS
    by_cases htop : S = ⊤
    · subst S
      exact Presieve.isSheafFor_top P
    · have heq : S = Sieve.generate (Presieve.singleton (gen b d X).2) := by
        apply le_antisymm
        · intro Y f hf
          rcases factor_or_endomorphism b d f with ⟨u, hu⟩ | ⟨rfl, he⟩
          · exact ⟨_, u, _, .mk, hu⟩
          · exact (htop (Sieve.id_mem_iff_eq_top.mp (he ▸ hf))).elim
        · apply (Sieve.generate_le_iff _ _).mpr
          intro Y f hf
          cases hf
          exact hS
      rw [heq]
      exact (Presieve.isSheafFor_iff_generate (P := P) _).mp (H X)

lemma F_sheaf : Presheaf.IsSheaf J₁ F := by
  apply (site_isSheaf false true F).mpr
  intro X
  cases X
  · simpa [gen] using (Presieve.isSheafFor_singleton_iso F (X := A))
  · simpa [gen] using (Presieve.isSheafFor_singleton_iso F (X := B))
  · simpa [gen] using (Presieve.isSheafFor_singleton_iso F (X := C))
  · change Presieve.IsSheafFor F (Presieve.singleton p)
    rw [Presieve.isSheafFor_singleton]
    intro x hx
    have he := hx leftArrow rightArrow (by rfl)
    change false = true at he
    contradiction

lemma G_sheaf : Presheaf.IsSheaf J₂ G := by
  apply (site_isSheaf true false G).mpr
  intro X
  cases X
  · simpa [gen] using (Presieve.isSheafFor_singleton_iso G (X := A))
  · change Presieve.IsSheafFor G (Presieve.singleton a)
    rw [Presieve.isSheafFor_singleton]
    intro x _
    exact ⟨(), Subsingleton.elim (α := Unit) _ _,
      fun y _ => Subsingleton.elim (α := Unit) _ _⟩
  · simpa [gen] using (Presieve.isSheafFor_singleton_iso G (X := C))
  · simpa [gen] using (Presieve.isSheafFor_singleton_iso G (X := D))

lemma no_sheaf : ¬ Presheaf.IsSheaf J₁ (J₂.sheafify F) := by
  intro h₁
  let K := J₂.sheafify F
  have h₂ : Presheaf.IsSheaf J₂ K := J₂.sheafify_isSheaf F
  have hGlueB : Presieve.IsSheafFor K (Presieve.singleton a) :=
    (site_isSheaf true false K).mp h₂ B
  have ha : Function.Injective (K.map a.op) :=
    Presieve.isSeparatedFor_singleton.mp hGlueB.isSeparatedFor
  let x : K.obj (op C) := (J₂.toSheafify F).app (op C) ()
  have hGlueD : Presieve.IsSheafFor K (Presieve.singleton p) :=
    (site_isSheaf false true K).mp h₁ D
  obtain ⟨y, _, _⟩ := Presieve.isSheafFor_singleton.mp hGlueD x (by
    intro Z q₁ q₂ _
    cases Z
    · have he : q₁ = q₂ := Subsingleton.elim (α := Unit) _ _
      rw [he]
    · apply ha
      have he : a ≫ q₁ = a ≫ q₂ := rfl
      change (K.map q₁.op ≫ K.map a.op) x = (K.map q₂.op ≫ K.map a.op) x
      rw [← K.map_comp, ← K.map_comp]
      change K.map (a ≫ q₁).op x = K.map (a ≫ q₂).op x
      rw [he]
    · have he : q₁ = q₂ := Subsingleton.elim (α := Unit) _ _
      rw [he]
    · exact Empty.elim q₁)
  exact Empty.elim ((J₂.sheafifyLift collapse G_sheaf).app (op D) y)

end SiteAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_80074.main) := by
  intro h
  exact SiteAux.no_sheaf (h SiteAux.Obj SiteAux.J₁ SiteAux.J₂
    SiteAux.refinement SiteAux.F SiteAux.F_sheaf).1
