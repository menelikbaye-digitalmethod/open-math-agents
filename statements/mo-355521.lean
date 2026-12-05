import Mathlib

/-!
Source: https://mathoverflow.net/questions/355521

We formalize the finite part of the question: is there a good class of embeddings of finite
posets such that a finite poset is a lattice if and only if it has the right lifting property
with respect to all of them? The asker calls good anything non-tautological, ideally small and
explicit; we make this precise as a finite family of order embeddings between finite posets
(the class of all embeddings is not finite up to isomorphism). Lifting is against the map to the
one-point poset: every monotone map out of the source extends along the embedding. A lattice is,
as usual, a nonempty poset in which every pair has a join and a meet (the empty poset is not
injective). The part on arbitrary posets and complete lattices is not formalized.
-/

namespace OMA.S_mo_355521

/-- A poset `L` has the right lifting property with respect to an order embedding `e : A ↪o B`
when every monotone map `A → L` extends along `e` to a monotone map `B → L`. -/
def HasRightLifting (L : Type) [PartialOrder L] {A B : Type} [PartialOrder A] [PartialOrder B]
    (e : A ↪o B) : Prop :=
  ∀ f : A →o L, ∃ g : B →o L, ∀ a, g (e a) = f a

/-- A poset is a lattice: it is nonempty and every pair of elements has a supremum and an
infimum. -/
def IsLatticePoset (L : Type) [PartialOrder L] : Prop :=
  Nonempty L ∧ ∀ a b : L, (∃ s, IsLUB {a, b} s) ∧ ∃ m, IsGLB {a, b} m

theorem main :
    ∃ (k : ℕ) (A B : Fin k → Type) (_ : ∀ i, Finite (A i)) (_ : ∀ i, Finite (B i))
      (_ : ∀ i, PartialOrder (A i)) (_ : ∀ i, PartialOrder (B i)) (e : ∀ i, A i ↪o B i),
      ∀ (L : Type) [Finite L] [PartialOrder L],
        IsLatticePoset L ↔ ∀ i, HasRightLifting L (e i) := by sorry

end OMA.S_mo_355521
