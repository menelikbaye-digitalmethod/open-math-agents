import Mathlib

/-!
# Transformation from the Bag monad to the List monad

Source: https://mathoverflow.net/questions/306031
Credit: @xor2k

The question (MathOverflow 306031) reads:
  The bag monad, sometimes called the multiset monad or free commutative monoid monad is a
  functor on Set that takes a set to its set of bags. [...] So, we can write the Bag data
  structure in terms of a monad Bag = (B, mu_B, eta_B). This is also true of lists. [...] So,
  we can write the List data structure as a monad, List = (L, mu_L, eta_L). I am looking for a
  map between Monads that will take the Bag monad to the List monad.
  Does this map exist?  Are there several ways to do it?

What is stated: the existence of a monad morphism from the bag monad to the list monad on the
category of sets (`main` says that one exists; the answer is no, see the proof file). The
follow-up question (are there several ways to do it?) becomes moot and is not stated, nor is
the edit about a permutation gadget.

Conventions and reading choices:
* The category of sets is `Type`. The bag monad is the free commutative monoid monad: `B X` is
  `Multiset X` (finite multisets), with unit `x ↦ {x}` and multiplication `Multiset.join`. The
  list monad (free monoid monad) is `List X` with unit `x ↦ [x]` and multiplication
  `List.flatten`.
* A map between monads from Bag to List is a monad morphism in the standard sense: a natural
  transformation `θ : B ⟹ L` (natural in all functions `f : X → Y`, the functor actions being
  `Multiset.map` and `List.map`) that commutes with the units, `θ {x} = [x]`, and with the
  multiplications, `θ_X ∘ mu_B = mu_L ∘ (L θ_X) ∘ θ_(B X)`; by naturality the other way of
  writing the horizontal composite `θ θ`, namely `θ_(L X) ∘ (B θ_X)`, is the same map.
-/

namespace OMA.S_mo_306031

/-- `θ` is a monad morphism from the bag (finite multiset) monad to the list monad on `Type`. -/
def IsMonadMorphism (θ : ∀ X : Type, Multiset X → List X) : Prop :=
  (∀ (X Y : Type) (f : X → Y) (m : Multiset X), θ Y (m.map f) = (θ X m).map f) ∧
  (∀ (X : Type) (x : X), θ X {x} = [x]) ∧
  (∀ (X : Type) (mm : Multiset (Multiset X)),
    θ X mm.join = ((θ (Multiset X) mm).map (θ X)).flatten)

/-- There is a monad morphism from the bag monad to the list monad. -/
theorem main : ∃ θ : ∀ X : Type, Multiset X → List X, IsMonadMorphism θ := by
  sorry

end OMA.S_mo_306031
