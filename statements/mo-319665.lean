import Mathlib

/-! # Could we form the homotopy category of a dg-category by inverting homotopic invertible morphisms?
Source: https://mathoverflow.stackexchange.com/questions/319665

We test the proposed localization on the following family of one-object dg
categories. For a field k the endomorphism dg algebra is k[T] in degree zero,
k[T]ε in degree -1, zero in other degrees, with ε² = 0 and d(fε)=Tf.
Thus Z⁰=k[T], B⁰=(T), and H⁰=k, with quotient map evaluation at zero.
The Leibniz identity in degree -2 is (Tf)g-f(Tg)=0.

The proposition below is the necessary universal property of the proposed
localization for this family, tested against one-object categories of
commutative monoids. Such functors are monoid homomorphisms. In a commutative
target, factorization up to natural isomorphism implies the displayed strict
factorization (conjugation by a unit is trivial). Its negation therefore
provides a counterexample to the proposed natural equivalence.
-/
namespace OMA.S_mo_319665

theorem main :
  ∀ (k : Type) [Field k] (M : Type) [CommMonoid M]
    (F : Polynomial k →* M),
    (∀ p : Polynomial k, IsUnit (Polynomial.eval 0 p) → IsUnit (F p)) →
    ∃ G : k →* M, G.comp (Polynomial.evalRingHom (0 : k)).toMonoidHom = F := by
  sorry
end OMA.S_mo_319665
