import Mathlib

/-!
Maximal antichains and Boolean intervals in finite distributive lattices

Source: https://mathoverflow.net/questions/382205

The question asks for a lattice-theoretic characterization of the elements of a
finite distributive lattice that correspond to maximal antichains of the dual poset.
The proposed characterization is that the element is the upper endpoint of a
maximal Boolean interval.

Formalization notes:
* We use the join-irreducible convention for Birkhoff duality, which the source
  allows. Under this convention an element corresponds to the maximal
  join-irreducibles below it.
* These maximal join-irreducibles already form an antichain. The left side tests
  maximality by requiring every join-irreducible to be comparable to one of them.
* An interval is Boolean when every element has a relative complement. In a
  distributive lattice this characterizes Boolean intervals. Maximality is by
  interval inclusion, so the criterion uses only order, meet, and join.
-/

namespace OMA.S_mo_382205

def BooleanInterval {L : Type*} [Lattice L] (lo hi : L) : Prop :=
  lo ≤ hi ∧ ∀ x, lo ≤ x → x ≤ hi → ∃ y, x ⊓ y = lo ∧ x ⊔ y = hi

def MaximalBooleanInterval {L : Type*} [Lattice L] (lo hi : L) : Prop :=
  BooleanInterval lo hi ∧
    ∀ lo' hi', BooleanInterval lo' hi' → lo' ≤ lo → hi ≤ hi' → lo' = lo ∧ hi' = hi

theorem main : ∀ (L : Type*) [DistribLattice L] [BoundedOrder L] [Finite L] (a : L),
    (∀ p : {p : L // SupIrred p}, ∃ q : {q : L // SupIrred q},
      Maximal (fun r : {r : L // SupIrred r} => (r : L) ≤ a) q ∧ (p ≤ q ∨ q ≤ p)) ↔
    ∃ lo, MaximalBooleanInterval lo a := by
  sorry

end OMA.S_mo_382205
