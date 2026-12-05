import Mathlib

/-!
# Constructor and destructor relations in an idempotent semiring

Source: https://mathoverflow.net/questions/450256

The source asks for a setting outside lambda calculus satisfying its constructor and
destructor equations. It also asks how to realize independent families of such operations.

`main` says that all four equations hold in the semiring of binary relations on an
array of natural numbers, for arbitrary finite families of positive arities.

## Formalization notes

* A family is indexed by `v : Fin m`, and its constructor labels are `Fin (arity v)`.
  Positive arity is required since the union of an empty family is empty.
* In the relation semiring, the empty relation is zero, the diagonal relation is one,
  and addition is union. The multiplication `SetRel.comp` applies its left factor first.
* The first two equalities match and mismatch labels within a family. The third
  reconstructs the identity by summing over labels. The fourth says that a constructor
  and a destructor from different families commute.
-/

namespace OMA.S_mo_450256

abbrev State (m : ℕ) := Fin m → ℕ

theorem main : ∀ (m : ℕ) (arity : Fin m → ℕ), (∀ v, 0 < arity v) →
    ∃ (C D : (v : Fin m) → Fin (arity v) → SetRel (State m) (State m)),
      (∀ v i j, i ≠ j → (C v i).comp (D v j) = ∅) ∧
      (∀ v i, (C v i).comp (D v i) = SetRel.id) ∧
      (∀ v, (⋃ i, (D v i).comp (C v i)) = SetRel.id) ∧
      ∀ v w, v ≠ w → ∀ i j, (C v i).comp (D w j) = (D w j).comp (C v i) := by
  sorry

end OMA.S_mo_450256
