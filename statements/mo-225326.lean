import Mathlib
/-! # Are vector spaces over a smooth scheme with constant fiber dimension locally free?
https://mathoverflow.net/questions/225326

Counterexample over Spec F₂. We use the functor of points: on commutative F₂-algebras the affine line is R ↦ R. Its sum, zero and inverse are the usual ones; scalar multiplication is the polynomial a²x. The underlying scheme is the affine line (hence finite type with a single one-dimensional fiber). On this one-point base a local linear trivialization would give linear bijections on all test algebras. -/
namespace OMA.S_mo_225326
abbrev K := ZMod 2
def act {R : Type} [CommRing R] (a x : R) := a^2*x
def VectorLaws (R : Type) [CommRing R] : Prop :=
  (∀ a b x : R, act (a+b) x = act a x + act b x) ∧
  (∀ a b x : R, act (a*b) x = act a (act b x)) ∧
  (∀ a x y : R, act a (x+y) = act a x + act a y) ∧
  (∀ x : R, act 1 x = x ∧ act 0 x = 0) ∧ (∀ a : R, act a 0 = 0)
theorem main : (∀ (R : Type) [CommRing R] [Algebra K R], VectorLaws R) ∧
  (∀ (R S : Type) [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (f : R →ₐ[K] S) (a x : R), f (act a x) = act (f a) (f x)) ∧
  ¬ ∃ n : ℕ, ∀ (R : Type) [CommRing R] [Algebra K R],
    ∃ e : R ≃ (Fin n → R), (∀ x y, e (x+y) = e x + e y) ∧
      ∀ a x, e (act a x) = a • e x := by sorry
end OMA.S_mo_225326
