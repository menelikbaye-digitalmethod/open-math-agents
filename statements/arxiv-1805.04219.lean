import Mathlib

/-!
# Lattice-valued ultrametrics and families of equivalence relations

Samuel Braunfeld, *Infinite Limits of Finite-Dimensional Permutation
Structures, and their Automorphism Groups: Between Model Theory and
Combinatorics*, Theorem 3.3.2.
https://arxiv.org/abs/1805.04219

For a finite lattice, an ultrametric valued in the lattice is equivalent
to a bounded meet-preserving family of equivalence relations on the same
set. The equivalence identifies distance-preserving maps with relation
embeddings on every subset, so it preserves partial isomorphisms and
homogeneity.
-/

namespace OMA.S_arxiv_1805_04219

universe u

structure Ultra (L : Type*) (X : Type u) [Lattice L] [OrderBot L] where
  dist : X → X → L
  zero_iff : ∀ x y, dist x y = ⊥ ↔ x = y
  symm : ∀ x y, dist x y = dist y x
  triangle : ∀ x y z, dist x z ≤ dist x y ⊔ dist y z

structure EqFamily (L : Type*) (X : Type u) [Lattice L] [BoundedOrder L] where
  rel : L → Setoid X
  meet_rel : ∀ a b, rel (a ⊓ b) = rel a ⊓ rel b
  bot_rel : rel ⊥ = ⊥
  top_rel : rel ⊤ = ⊤

theorem main : ∀ (L : Type*) [Lattice L] [BoundedOrder L] [Finite L],
    ∃ e : ∀ X : Type u, Ultra L X ≃ EqFamily L X,
      (∀ (X : Type u) (d : Ultra L X) (a : L) (x y : X),
        (e X d).rel a x y ↔ d.dist x y ≤ a) ∧
      (∀ (X Y : Type u) (d : Ultra L X) (d' : Ultra L Y)
        (S : Set X) (f : S → Y),
        (∀ x y : S, d'.dist (f x) (f y) = d.dist x y) ↔
          Function.Injective f ∧
            ∀ (a : L) (x y : S), (e X d).rel a x y ↔ (e Y d').rel a (f x) (f y)) := by
  sorry

end OMA.S_arxiv_1805_04219
