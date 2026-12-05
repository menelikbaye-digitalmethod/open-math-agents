import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.GroupTheory.Perm.Basic

/-!
# Word length for an m-transitive set of permutations

Source: https://mathoverflow.net/questions/454454
Credit: @OriRune

The question is phrased in terms of products of members of the specified set,
so the generating set is not enlarged by adjoining inverses.
-/

namespace OMA.S_mo_454454

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

/-- Every ordered tuple of `m` different points can be sent to any other such tuple
by a single element of the specified set. -/
def TupleTransitive {n : ℕ} (m : ℕ) (S : Set (Perm n)) : Prop :=
  ∀ u v : Fin m ↪ Fin n, ∃ σ ∈ S, ∀ i, σ (u i) = v i

theorem main :
    ∃ C : ℕ, 0 < C ∧
      ∀ (n m : ℕ) (S : Set (Perm n)), 3 < m → m ≤ n →
        TupleTransitive m S →
        ∀ σ ∈ Subgroup.closure S,
          ∃ w : List (Perm n),
            (∀ π ∈ w, π ∈ S) ∧ w.prod = σ ∧ w.length * m ≤ C * n := by
  sorry

end OMA.S_mo_454454
