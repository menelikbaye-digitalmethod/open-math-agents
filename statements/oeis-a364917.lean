import Mathlib

/-!
# OEIS A364917: predicted stabilization orders of cyclic automorphism towers

[Source](https://oeis.org/A364917)

Start with a cyclic group of order `n` and take its automorphism group at each
step. The entry predicts the orders of the stabilized groups in the two
displayed families and identifies their stages in the tower.
-/

namespace OMA.S_oeis_a364917

open CategoryTheory

/-- The tower starts at stage zero with the cyclic group of order `n`. -/
def tower (n : ℕ) : ℕ → GrpCat.{0}
  | 0 => GrpCat.of (Multiplicative (ZMod n))
  | k + 1 => GrpCat.of (MulAut (tower n k))

/-- At the named stage the group has the specified order and is isomorphic
to its automorphism group. -/
def Stabilized (n stage order : ℕ) : Prop :=
  Nat.card (tower n stage) = order ∧
    Nonempty (tower n stage ≃* tower n (stage + 1))

theorem main :
    (∀ n ∈ ({344, 392, 516, 588} : Finset ℕ), Stabilized n 7 2322432) ∧
    (∀ n ∈ ({1033, 2066} : Finset ℕ), Stabilized n 8 278691840) ∧
    (∀ n ∈ ({1032, 1176} : Finset ℕ), Stabilized n 7 278691840) := by
  sorry

end OMA.S_oeis_a364917
