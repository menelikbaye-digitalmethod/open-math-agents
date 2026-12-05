import Mathlib
/-! # One parameter subgroups of reductive algebraic groups
https://mathoverflow.net/questions/466175

Use the functor of points of the given group over F. A one-parameter subgroup
is a natural family of group homomorphisms from units. To find all of them,
take the points over the one-variable Laurent ring and retain precisely those
satisfying the generic multiplication equation over the two-variable Laurent
ring. The criterion works over any field and for arbitrary group functors.
-/
namespace OMA.S_mo_466175
universe u v
variable (F : Type u) [Field F]
abbrev L := AddMonoidAlgebra F ℤ
abbrev D := AddMonoidAlgebra F (ℤ × ℤ)
variable {F} {A : Type u} [CommRing A] [Algebra F A]
noncomputable def ev (x : Aˣ) : L F →ₐ[F] A := AddMonoidAlgebra.lift F A ℤ
  { toFun := fun n => ((x ^ n.toAdd : Aˣ) : A), map_one' := by simp, map_mul' := by intros; simp [zpow_add] }
noncomputable def gen {M : Type v} [AddCommGroup M] (m : M) : (AddMonoidAlgebra F M)ˣ :=
  Units.map (AddMonoidAlgebra.of F M) (toUnits (Multiplicative.ofAdd m))
structure Points (F : Type u) [Field F] where
  obj : (A : Type u) → [CommRing A] → [Algebra F A] → Type u
  grp : ∀ A [CommRing A] [Algebra F A], Group (obj A)
  map : ∀ {A B : Type u} [CommRing A] [Algebra F A] [CommRing B] [Algebra F B],
    (A →ₐ[F] B) → @MonoidHom (obj A) (obj B) (grp A).toMulOne (grp B).toMulOne
  comp : ∀ {A B C : Type u} [CommRing A] [Algebra F A] [CommRing B] [Algebra F B] [CommRing C] [Algebra F C] (f : A →ₐ[F] B) (g : B →ₐ[F] C) (a : obj A), map g (map f a) = map (g.comp f) a
  ident : ∀ {A : Type u} [CommRing A] [Algebra F A] (a : obj A), map (AlgHom.id F A) a = a
structure Cochar (G : Points F) where
  hom : ∀ (A : Type u) [CommRing A] [Algebra F A], @MonoidHom Aˣ (G.obj A) inferInstance (G.grp A).toMulOne
  nat : ∀ {A B : Type u} [CommRing A] [Algebra F A] [CommRing B] [Algebra F B] (f : A →ₐ[F] B) (x : Aˣ), G.map f (hom A x) = hom B (Units.map f.toMonoidHom x)
theorem main : ∀ (G : Points F), letI := G.grp; Nonempty (Cochar G ≃ {p : G.obj (L F) //
  G.map (ev (gen (F:=F) ((1,0) : ℤ × ℤ) * gen ((0,1) : ℤ × ℤ))) p =
  G.map (ev (gen ((1,0) : ℤ × ℤ))) p * G.map (ev (gen ((0,1) : ℤ × ℤ))) p}) := by sorry
end OMA.S_mo_466175
