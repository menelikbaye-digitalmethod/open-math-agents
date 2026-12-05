import Mathlib
/-! # Are V-modules uniquely (nicely) enrichable?
https://mathoverflow.net/questions/452511 -/
open CategoryTheory MonoidalCategory
namespace OMA.S_mo_452511
universe u v w z
variable {V : Type u} {M : Type v} [Category.{w} V] [MonoidalCategory V] [Category.{z} M]
abbrev L (A : V ⥤ M ⥤ M) (a : V) := A.obj a
abbrev T (A : V ⥤ M ⥤ M) {a b : V} (f : a ⟶ b) (x : M) := (A.map f).app x
abbrev h (H : Mᵒᵖ ⥤ M ⥤ V) (x y : M) := (H.obj (Opposite.op x)).obj y
structure ClosedModule (A : V ⥤ M ⥤ M) (H : Mᵒᵖ ⥤ M ⥤ V) where
  un : ∀ (a : V) (x y : M), (a ⟶ h H x y) ≃ ((L A a).obj x ⟶ y)
  par : ∀ {a b : V} {x y : M} (p : a ⟶ b) (q : b ⟶ h H x y), un _ _ _ (p ≫ q) = T A p x ≫ un _ _ _ q
  src : ∀ {a : V} {x y z : M} (p : a ⟶ h H y z) (f : x ⟶ y), un _ _ _ (p ≫ (H.map f.op).app z) = (L A a).map f ≫ un _ _ _ p
  tgt : ∀ {a : V} {x y z : M} (p : a ⟶ h H x y) (f : y ⟶ z), un _ _ _ (p ≫ (H.obj (.op x)).map f) = un _ _ _ p ≫ f
  l : ∀ x : M, (L A (𝟙_ V)).obj x ≅ x
  a : ∀ (u v : V) (x : M), (L A u).obj ((L A v).obj x) ≅ (L A (u ⊗ v)).obj x
  l_nat : ∀ {x y : M} (f : x ⟶ y), (L A (𝟙_ V)).map f ≫ (l y).hom = (l x).hom ≫ f
  a_nat_x : ∀ (u v : V) {x y : M} (f : x ⟶ y), (a u v x).hom ≫ (L A (u ⊗ v)).map f = (L A u).map ((L A v).map f) ≫ (a u v y).hom
  a_nat_u : ∀ {u u' : V} (f : u ⟶ u') (v : V) (x : M), (a u v x).hom ≫ T A (f ▷ v) x = T A f ((L A v).obj x) ≫ (a u' v x).hom
  a_nat_v : ∀ (u : V) {v v' : V} (f : v ⟶ v') (x : M), (a u v x).hom ≫ T A (u ◁ f) x = (L A u).map (T A f x) ≫ (a u v' x).hom
  pent : ∀ (u v w : V) (x : M), (a u v ((L A w).obj x)).hom ≫ (a (u ⊗ v) w x).hom ≫ T A (α_ u v w).hom x = (L A u).map (a v w x).hom ≫ (a u (v ⊗ w) x).hom
  tr : ∀ (u : V) (x : M), (a u (𝟙_ V) x).hom ≫ T A (ρ_ u).hom x = (L A u).map (l x).hom
  tl : ∀ (u : V) (x : M), (a (𝟙_ V) u x).hom ≫ T A (λ_ u).hom x = (l ((L A u).obj x)).hom
structure Ops (H : Mᵒᵖ ⥤ M ⥤ V) where
  i : ∀ x : M, 𝟙_ V ⟶ h H x x
  c : ∀ x y z : M, h H y z ⊗ h H x y ⟶ h H x z
variable {A : V ⥤ M ⥤ M} {H : Mᵒᵖ ⥤ M ⥤ V}
abbrev ev (D : ClosedModule A H) (x y : M) := D.un _ x y (𝟙 _)
def Nice (D : ClosedModule A H) (E : Ops H) : Prop :=
  (∀ x, D.un _ _ _ (E.i x) = (D.l x).hom) ∧
  (∀ x y z, (D.a _ _ x).hom ≫ D.un _ _ _ (E.c x y z) = (L A _).map (ev D x y) ≫ ev D y z)
def Laws (E : Ops H) : Prop :=
  (∀ x y, (E.i y ▷ h H x y) ≫ E.c x y y = (λ_ (h H x y)).hom) ∧
  (∀ x y, (h H x y ◁ E.i x) ≫ E.c x x y = (ρ_ (h H x y)).hom) ∧
  (∀ x y z t, (E.c y z t ▷ h H x y) ≫ E.c x y t = (α_ (h H z t) (h H y z) (h H x y)).hom ≫ (h H z t ◁ E.c x y z) ≫ E.c x z t)
/-- There is exactly one enrichment whose composition evaluates by iterated evaluation.
On arbitrary parameterized arrows it composes their mates by the module action. -/
theorem main : ∀ {V : Type u} {M : Type v} [Category.{w} V] [MonoidalCategory V]
    [SymmetricCategory V] [MonoidalClosed V] [Category.{z} M]
    (A : V ⥤ M ⥤ M) (H : Mᵒᵖ ⥤ M ⥤ V) (D : ClosedModule A H),
    ∃! E : Ops H, Nice D E ∧ Laws E ∧
      ∀ {u v : V} {x y z : M} (p : u ⟶ h H y z) (q : v ⟶ h H x y),
       (D.a u v x).hom ≫ D.un _ _ _ ((p ⊗ₘ q) ≫ E.c x y z) = (L A u).map (D.un _ _ _ q) ≫ D.un _ _ _ p := by sorry
end OMA.S_mo_452511
