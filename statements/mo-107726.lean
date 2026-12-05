import Mathlib

/-!
# How many more join-irreducibles can there be in a sub join-semilattice of a finite lattice?

Source: https://mathoverflow.net/questions/107726
Credit: @zarnab222-dev

For a finite lattice L and a sub join-semilattice S, the source notes that |M(S)| <= |M(L)| and asserts:
However one can have |J(S)| > |J(L)| e.g. take L = 2^3 and remove an atom to form S.
This states that example: with L the Boolean lattice of all subsets of a 3-element set (join = union)
and S obtained by removing the atom {0}, S is closed under joins and has 4 join-irreducible elements,
while L has 3, so |J(S)| > |J(L)|.
Conventions: the 3-element set is Fin 3; an element x of a finite join-semilattice T with least element
the empty set is join-irreducible when x is not the empty set and x = y join z with y, z in T forces
x = y or x = z.
-/

namespace OMA.S_mo_107726

/-- The Boolean lattice 2^3, as all subsets of Fin 3. -/
def L : Finset (Finset (Fin 3)) := Finset.univ

/-- S: the Boolean lattice with the atom {0} removed. -/
def S : Finset (Finset (Fin 3)) := L.erase {0}

/-- The join-irreducible elements of a union-closed family T containing the empty set. -/
def J (T : Finset (Finset (Fin 3))) : Finset (Finset (Fin 3)) :=
  T.filter fun x => x ≠ ∅ ∧ ∀ y ∈ T, ∀ z ∈ T, y ∪ z = x → y = x ∨ z = x

theorem main : ∅ ∈ S ∧ (∀ y ∈ S, ∀ z ∈ S, y ∪ z ∈ S) ∧ (J L).card = 3 ∧ (J S).card = 4 ∧
    (J L).card < (J S).card := by
  sorry

end OMA.S_mo_107726
