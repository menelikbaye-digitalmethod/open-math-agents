import Mathlib

/-!
# Is the category of abstract $\sigma$-algebras the pro-category of countable discrete spaces?

Source: https://mathoverflow.net/questions/330816
Credit: @pankajarm

What is stated: step A) of the three things the asker says must be shown, namely that the
contravariant functor sending a countable set X to the sigma-algebra Hom(X, F_2) (the power set
of X, ordered pointwise) is an equivalence onto the full subcategory C of sigma-algebras
isomorphic to such power sets. The functor is essentially surjective onto C by the definition of
C, so the content is that it is fully faithful: for countable sets X and Y, (1) for every map
f : X → Y the preimage map from subsets of Y to subsets of X is a map of abstract sigma-algebras,
and (2) every map of abstract sigma-algebras from the power set of Y to the power set of X is the
preimage map of exactly one f : X → Y.
Reading choices: Hom(X, F_2) with the pointwise order is identified with `Set X`. A map of
abstract sigma-algebras (a map of Boolean algebras preserving countable meets and joins) is
spelled out as `IsSigmaHom`: it preserves bottom, top, binary joins and meets, complements, and
joins and meets of sequences indexed by the natural numbers. Countable includes finite and empty.
Asks left out: steps B) (sigma-alg is the ind-category of C) and C) (the topological description
of the pro-category), and hence the title question itself.
How it is settled: proved in the proof file; the point x is sent to the unique y with x in the
image of the singleton of y, which exists because the singletons of Y form a countable cover.
-/

namespace OMA.S_mo_330816

/-- A map of abstract sigma-algebras between two power sets: a Boolean algebra map that
preserves countable joins and meets. -/
def IsSigmaHom {X Y : Type} (φ : Set Y → Set X) : Prop :=
  φ ∅ = ∅ ∧ φ Set.univ = Set.univ ∧
  (∀ S T : Set Y, φ (S ∪ T) = φ S ∪ φ T) ∧
  (∀ S T : Set Y, φ (S ∩ T) = φ S ∩ φ T) ∧
  (∀ S : Set Y, φ Sᶜ = (φ S)ᶜ) ∧
  (∀ s : ℕ → Set Y, φ (⋃ n, s n) = ⋃ n, φ (s n)) ∧
  (∀ s : ℕ → Set Y, φ (⋂ n, s n) = ⋂ n, φ (s n))

theorem main : ∀ (X Y : Type) [Countable X] [Countable Y],
    (∀ f : X → Y, IsSigmaHom (fun S : Set Y => f ⁻¹' S)) ∧
    (∀ φ : Set Y → Set X, IsSigmaHom φ → ∃! f : X → Y, ∀ S : Set Y, φ S = f ⁻¹' S) := by sorry

end OMA.S_mo_330816
