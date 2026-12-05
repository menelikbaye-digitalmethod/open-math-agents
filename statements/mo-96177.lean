import Mathlib

namespace OMA.S_mo_96177

abbrev Plane (k : Type*) [Field k] := MvPolynomial (Fin 2) k
abbrev Overlap (k : Type*) [Field k] := Localization.Away (MvPolynomial.X (0 : Fin 2) : Plane k)

noncomputable def ratio (k : Type*) [Field k] : Overlap k :=
  algebraMap (Plane k) (Overlap k) (MvPolynomial.X 0)

def LocalLift (k : Type*) [Field k] : Prop :=
  ∀ (B : Type*) [CommRing B] [Algebra k B] (π : B →ₐ[k] Overlap k)
    (ι : Overlap k →ₗ[k] B), Function.Surjective π → Function.Injective ι →
    (∀ b, π b = 0 ↔ ∃ a, ι a = b) → (∀ b a, b * ι a = ι (π b * a)) →
    ∃ e : DualNumber (Overlap k) ≃ₐ[k] B, (∀ x, π (e x) = x.fst) ∧
      (∀ a, e (TrivSqZeroExt.inr a) = ι a) ∧
      IsUnit (e (TrivSqZeroExt.inl (ratio k))) ∧
      π (e (TrivSqZeroExt.inl (ratio k))) = ratio k

abbrev Torus (k : Type*) [Semiring k] := AddMonoidAlgebra k (ℤ × ℤ)

noncomputable def mon {k : Type*} [Field k] (a b : ℤ) : Torus k :=
  AddMonoidAlgebra.single (a,b) 1

noncomputable def chartOne {k : Type*} [Field k] (a b : ℤ) : DualNumber (Torus k) :=
  (mon a b, AddMonoidAlgebra.single (a-1,b-1) (b : k))

noncomputable def chartTwo {k : Type*} [Field k] (a b : ℤ) : DualNumber (Torus k) :=
  (mon a b, AddMonoidAlgebra.single (a-1,b-1) (-(a : k)))

def multiplyLifts {R : Type*} [CommRing R] (x y : DualNumber R) : DualNumber R := x * y

noncomputable def liftingProduct (k : Type*) [Field k] : DualNumber (Torus k) :=
  multiplyLifts (multiplyLifts (TrivSqZeroExt.inl (mon 1 0)) (chartOne (-1) 1)) (chartTwo 0 (-1))

def IsCechBoundary {k : Type*} [Field k] (s : Torus k) : Prop :=
  ∃ f g h : Torus k,
    (∀ a b : ℤ, b < 0 → f.coeff (a,b) = 0) ∧
    (∀ a b : ℤ, -3 < a+b → g.coeff (a,b) = 0) ∧
    (∀ a b : ℤ, a < 0 → h.coeff (a,b) = 0) ∧ s = f+g+h

theorem main : ∀ (k : Type) [Field k], LocalLift.{0,0} k ∧
    (liftingProduct k).fst = 1 ∧ (liftingProduct k).snd = mon (-1) (-1) ∧
    ¬ IsCechBoundary (liftingProduct k).snd ∧
    (∀ m : ℤ, IsCechBoundary (m • (liftingProduct k).snd) ↔ (m : k) = 0) := by sorry

end OMA.S_mo_96177
