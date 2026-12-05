import Mathlib

/-!
# Is the monoid of all cancellative finitely generated commutative monoids cancellative?

Source: https://mathoverflow.net/questions/432310

The question: let Mon' be the set of isomorphism classes of (small) commutative, unital,
cancellative monoids, a commutative monoid under the product (M, N) ↦ M × N. Restrict to finitely
generated monoids Mon ⊆ Mon'. Q: Is Mon a cancellative monoid?

The answer given here is no. `main` is the claim exactly as asked, and the proof file refutes it.
The monoids are written additively, as in the source (`a + t = b + t` implies `a = b`), so they are
Mathlib's `AddCancelCommMonoid`s. Finitely generated means that some finite set generates the whole
monoid as a submonoid. Two monoids give the same isomorphism class when there is an additive
isomorphism between them, and the product of classes is the Cartesian product. Cancellativity of
Mon therefore reads: if `M × T` is isomorphic to `N × T` then `M` is isomorphic to `N`. Small is
read as lying in one universe `Type u`, and the statement is made for every universe.

Asks left out: the weaker versions (saturated monoids, torsion-free associated group), the relative
variants over a fixed base monoid, and what such a monoid says about the base.

The question had no accepted answer when read (2026-11-29 UTC). The answer and the proof here are
this submission's own, not taken from the source.

Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_432310

universe u

theorem main :
    ∀ (M N T : Type u) [AddCancelCommMonoid M] [AddCancelCommMonoid N] [AddCancelCommMonoid T],
      (∃ s : Finset M, AddSubmonoid.closure (↑s : Set M) = ⊤) →
      (∃ s : Finset N, AddSubmonoid.closure (↑s : Set N) = ⊤) →
      (∃ s : Finset T, AddSubmonoid.closure (↑s : Set T) = ⊤) →
      Nonempty ((M × T) ≃+ (N × T)) → Nonempty (M ≃+ N) := by
  sorry

end OMA.S_mo_432310
