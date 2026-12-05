import Mathlib

/-!
# Product-decomposition of distributive lattices

Source: https://mathoverflow.net/questions/97844
Credit: @joaonevess

> Is there any inner property of the lattice that characterizes the number $n$ in a different, preferably easy, way?

The revised question states the following criterion.

> For each $n \in \mathbb{N}$, a bounded distributive lattice $\mathbf{D}$ can be written as the direct product of $n$ product-irreducible bounded distributive lattices if the there exist $n$ (but not more) elements $a_1,\ldots,a_n \in D \setminus \{0\}$ such that $a_i \wedge a_j = 0$ for all $i \neq j$ and $\bigvee a_i = 1$.

The answer on complemented elements explains that partitions of unity in a
bounded distributive lattice correspond to finite product decompositions.

The statement gives the proposed maximal partition criterion in both
directions, for bounded distributive lattices with no finiteness
assumption. A finite set is a partition of unity when it has precisely
the nonzero, meet and join conditions above. Product factors are
nontrivial and product-irreducible if every binary product representation
has a one-element factor. Order isomorphisms of bounded lattices preserve
meet, join, bottom and top, so an order isomorphism represents a lattice
product decomposition. The statement also includes the two precise
propositions given in the original question. For Boolean algebras, the
number of elements is $2^n$ exactly when there are $n$ product-irreducible
Boolean factors. For finite bounded distributive lattices, $n$ connected
components of the comparability graph of nonzero join-irreducible elements
suffice for the corresponding decomposition. This graph joins distinct
comparable elements, which has the same connected components as the Hasse
diagram in the finite case. Mathlib's `SupIrred` includes nonzeroness.
The request for a bibliographic reference is outside these mathematical
claims.
-/

namespace OMA.S_mo_97844

open Finset

def DirectlyIndecomposable (D : Type) [DistribLattice D] [BoundedOrder D] : Prop :=
  Nontrivial D ∧
    ∀ (A B : Type) [DistribLattice A] [BoundedOrder A] [DistribLattice B] [BoundedOrder B],
      Nonempty (D ≃o A × B) → Subsingleton A ∨ Subsingleton B

def HasDecomposition (D : Type) [DistribLattice D] [BoundedOrder D] (n : ℕ) : Prop :=
  ∃ (A : Fin n → Type) (_ : ∀ i, DistribLattice (A i)) (_ : ∀ i, BoundedOrder (A i)),
    (∀ i, DirectlyIndecomposable (A i)) ∧ Nonempty (D ≃o (∀ i, A i))

def IsUnitPartition {D : Type} [DistribLattice D] [BoundedOrder D] (s : Finset D) : Prop :=
  (∀ a ∈ s, a ≠ ⊥) ∧
    (∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint a b) ∧
    s.sup id = ⊤

def BooleanIrreducible (B : Type) [BooleanAlgebra B] : Prop :=
  Nontrivial B ∧
    ∀ (A C : Type) [BooleanAlgebra A] [BooleanAlgebra C],
      Nonempty (B ≃o A × C) → Subsingleton A ∨ Subsingleton C

def HasBooleanDecomposition (B : Type) [BooleanAlgebra B] (n : ℕ) : Prop :=
  ∃ (A : Fin n → Type) (_ : ∀ i, BooleanAlgebra (A i)),
    (∀ i, BooleanIrreducible (A i)) ∧ Nonempty (B ≃o (∀ i, A i))

def comparability (V : Type) [PartialOrder V] : SimpleGraph V where
  Adj x y := x ≠ y ∧ (x ≤ y ∨ y ≤ x)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem main :
    (∀ (D : Type) [DistribLattice D] [BoundedOrder D] (n : ℕ),
      HasDecomposition D n ↔
      (∃ s : Finset D, IsUnitPartition s ∧ s.card = n) ∧
        ∀ s : Finset D, IsUnitPartition s → s.card ≤ n) ∧
    (∀ (B : Type) [BooleanAlgebra B] (n : ℕ),
      HasBooleanDecomposition B n ↔ Finite B ∧ Nat.card B = 2 ^ n) ∧
    (∀ (D : Type) [DistribLattice D] [BoundedOrder D] [Finite D] (n : ℕ),
      Nat.card (comparability {a : D // SupIrred a}).ConnectedComponent = n →
        HasDecomposition D n) := by
  sorry

end OMA.S_mo_97844
