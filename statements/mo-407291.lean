import Mathlib
/-! # Adjunctions with respect to profunctors
https://mathoverflow.net/questions/407291

The two composites with the representable profunctors are computed by coends.
Use their set-valued quotient presentations, specifying naturality on generators. -/
namespace OMA.S_mo_407291
open CategoryTheory Opposite
universe u v
variable {W X Y V : Type u} [Category.{v} W] [Category.{v} X] [Category.{v} Y] [Category.{v} V]
def act {C D : Type u} [Category.{v} C] [Category.{v} D] (F : C × D ⥤ Type v) {c c' : C} {d d' : D} (f : c ⟶ c') (g : d ⟶ d') (p : F.obj (c,d)) : F.obj (c',d') := F.map (X := (c,d)) (Y := (c',d')) (f,g) p
variable (P : Wᵒᵖ × Y ⥤ Type v) (Q : Xᵒᵖ × V ⥤ Type v) (L : X ⥤ W) (R : Y ⥤ V)
abbrev A := L.op.prod (𝟭 Y) ⋙ P
abbrev B := (𝟭 Xᵒᵖ).prod R ⋙ Q
inductive Slide (z : Xᵒᵖ × Y) : (Σ w : W, (L.obj z.1.unop ⟶ w) × P.obj (op w,z.2)) → (Σ w : W, (L.obj z.1.unop ⟶ w) × P.obj (op w,z.2)) → Prop where
| move {w w' : W} (h : w ⟶ w') (a : L.obj z.1.unop ⟶ w) (p : P.obj (op w',z.2)) : Slide z ⟨w',a ≫ h,p⟩ ⟨w,a,act P h.op (𝟙 _) p⟩
inductive Shift (z : Xᵒᵖ × Y) : (Σ t : V, Q.obj (z.1,t) × (t ⟶ R.obj z.2)) → (Σ t : V, Q.obj (z.1,t) × (t ⟶ R.obj z.2)) → Prop where
| move {t s : V} (h : t ⟶ s) (q : Q.obj (z.1,t)) (b : s ⟶ R.obj z.2) : Shift z ⟨t,q,h ≫ b⟩ ⟨s,act Q (𝟙 _) h q,b⟩
abbrev LC (z) := Quot (Slide P L z)
abbrev RC (z) := Quot (Shift Q R z)
def CompositeIso := ∃ e : ∀ z, LC P L z ≃ RC Q R z, ∀ {z z' : Xᵒᵖ × Y} (f : z ⟶ z') (w : W) (a : L.obj z.1.unop ⟶ w) (p : P.obj (op w,z.2)) (t : V) (q : Q.obj (z.1,t)) (b : t ⟶ R.obj z.2), e z (Quot.mk _ ⟨w,a,p⟩) = Quot.mk _ ⟨t,q,b⟩ → e z' (Quot.mk _ ⟨w,L.map f.1.unop ≫ a,act P (𝟙 _) f.2 p⟩) = Quot.mk _ ⟨t,act Q f.1 (𝟙 _) q,b ≫ R.map f.2⟩
theorem main : ∀ (P : Wᵒᵖ × Y ⥤ Type v) (Q : Xᵒᵖ × V ⥤ Type v) (L : X ⥤ W) (R : Y ⥤ V), Nonempty (A P L ≅ B Q R) ↔ CompositeIso P Q L R := by sorry
end OMA.S_mo_407291
