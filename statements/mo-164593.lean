import Mathlib
/-! # Banach space interpolation theory in terms of categories
https://mathoverflow.net/questions/164593

Package the intermediate spaces at two parameters as a new couple. For a
functorial interpolation method, embedded-space reiteration is equivalent to
an affine composition law for the resulting endofunctors, up to the canonical
natural isomorphism (identity on the common ambient vector space).
-/
namespace OMA.S_mo_164593
open CategoryTheory
universe u
structure Ambient where
  V : Type u
  [add : AddCommGroup V]
  [mod : Module ℂ V]
  [top : TopologicalSpace V]
  [haus : T2Space V]
  [cadd : ContinuousAdd V]
  [csmul : ContinuousSMul ℂ V]
instance (A : Ambient) : AddCommGroup A.V := A.add
instance (A : Ambient) : Module ℂ A.V := A.mod
instance (A : Ambient) : TopologicalSpace A.V := A.top
structure Space (A : Ambient.{u}) where
  E : Type u
  [ng : NormedAddCommGroup E]
  [ns : NormedSpace ℂ E]
  [complete : CompleteSpace E]
  emb : E →ₗ[ℂ] A.V
  inj : Function.Injective emb
  cont : Continuous emb
instance {A : Ambient} (X : Space A) : NormedAddCommGroup X.E := X.ng
instance {A : Ambient} (X : Space A) : NormedSpace ℂ X.E := X.ns
instance {A : Ambient} (X : Space A) : CompleteSpace X.E := X.complete
structure Couple where
  A : Ambient.{u}
  left : Space A
  right : Space A
def Acts {A B : Ambient.{u}} (f : A.V →ₗ[ℂ] B.V) (X : Space A) (Y : Space B) :=
  ∃ g : X.E →L[ℂ] Y.E, ∀ x, Y.emb (g x) = f (X.emb x)
def actsId {A : Ambient} (X : Space A) : Acts LinearMap.id X X :=
  ⟨ContinuousLinearMap.id ℂ _, fun _ => rfl⟩
def actsComp {A B C : Ambient} {f : A.V →ₗ[ℂ] B.V} {g : B.V →ₗ[ℂ] C.V} {X : Space A} {Y : Space B} {Z : Space C} (h : Acts f X Y) (k : Acts g Y Z) : Acts (g.comp f) X Z := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,k⟩ := k
  exact ⟨q.comp p, fun x => (k (p x)).trans (congrArg g (h x))⟩
instance : Category Couple.{u} where
  Hom X Y := {f : X.A.V →ₗ[ℂ] Y.A.V // Acts f X.left Y.left ∧ Acts f X.right Y.right}
  id X := ⟨LinearMap.id, actsId _, actsId _⟩
  comp f g := ⟨g.val.comp f.val, actsComp f.property.1 g.property.1, actsComp f.property.2 g.property.2⟩
  id_comp _ := Subtype.ext rfl
  comp_id _ := Subtype.ext rfl
  assoc _ _ _ := Subtype.ext rfl
abbrev Param := Set.Ioo (0:ℝ) 1
def mix (a b t : Param) : Param := ⟨(1-t.val)*a.val+t.val*b.val, by
  have ha := a.property.1
  have hb := b.property.1
  have ht := t.property.1
  have ht' : 0 < 1 - t.val := sub_pos.mpr t.property.2
  constructor
  · positivity
  · have h := mul_pos ht' (sub_pos.mpr a.property.2)
    have k := mul_pos ht (sub_pos.mpr b.property.2)
    nlinarith⟩
structure Method where
  atP : (X : Couple.{u}) → Param → Space X.A
  bounded : ∀ {X Y : Couple.{u}} (f : X ⟶ Y) t, Acts f.val (atP X t) (atP Y t)
def restrict (I : Method.{u}) (a b : Param) : Couple.{u} ⥤ Couple.{u} where
  obj X := ⟨X.A,I.atP X a,I.atP X b⟩
  map f := ⟨f.val,I.bounded f a,I.bounded f b⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl
/-- Analytic reiteration uses the identity on the embedded vectors, not an
arbitrary isomorphism between Banach spaces. -/
def Same {A : Ambient} (X Y : Space A) := ∃ e : X.E ≃L[ℂ] Y.E, ∀ x, Y.emb (e x) = X.emb x
theorem main : ∀ (I : Method.{u}),
  (∀ X a b t, a < b → Same (I.atP ((restrict I a b).obj X) t) (I.atP X (mix a b t))) ↔
  (∀ a b c d : Param, a < b → c < d → ∃ η : (restrict I a b ⋙ restrict I c d) ≅ restrict I (mix a b c) (mix a b d),
    ∀ X, (η.hom.app X).val = LinearMap.id ∧ (η.inv.app X).val = LinearMap.id) := by sorry
end OMA.S_mo_164593
