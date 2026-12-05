import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Fintype.Card

/-!
Source: https://mathoverflow.net/questions/283324

For a finite group with generating set S, the radius-n word ball is the
n-fold product of S, its inverses, and the identity. Its size is
submultiplicative. Once two consecutive ball sizes agree, all later
balls coincide as sets. The assertions also hold inside a proper subgroup.
-/
namespace OMA.S_mo_283324

open scoped Pointwise

def ball {G : Type*} [Group G] [DecidableEq G] (S : Finset G) (n : ℕ) : Finset G :=
  (insert 1 (S ∪ S⁻¹)) ^ n

theorem main :
    ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (S : Finset G) (n m : ℕ),
      (ball S (n + m)).card ≤ (ball S n).card * (ball S m).card ∧
      ((ball S n).card = (ball S (n + 1)).card → ball S (n + m) = ball S n) := by
  sorry

end OMA.S_mo_283324
