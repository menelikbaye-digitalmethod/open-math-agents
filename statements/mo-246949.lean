import Mathlib

/-!
Title: A graded analogue of elementary row operations for supermatrices.
Source: https://mathoverflow.net/questions/246949

A homogeneous matrix is one whose entry in row `i`, column `j` has the
corresponding parity. Adding a multiple of row `j` to row `i` is allowed
with a coefficient of parity `p i + p j`; the result also records
invertibility and the converse detected by an elementary matrix.
-/
namespace OMA.S_mo_246949

def Homogeneous {R I J : Type*} [Ring R] (A : ZMod 2 → AddSubgroup R)
    (p : I → ZMod 2) (q : J → ZMod 2) (d : ZMod 2)
    (M : Matrix I J R) : Prop :=
  ∀ i j, M i j ∈ A (p i + q j + d)

def rowAdd {R I J : Type*} [Ring R] [DecidableEq I]
    (i j : I) (a : R) (M : Matrix I J R) : Matrix I J R :=
  fun k l => if k = i then M k l + a * M j l else M k l

theorem main :
    ∀ {R I J : Type*} [Ring R] [DecidableEq I]
      (A : ZMod 2 → AddSubgroup R) [SetLike.GradedMonoid A]
      (p : I → ZMod 2) (q : J → ZMod 2) (d : ZMod 2)
      (i j : I) (a : R),
      (∀ (ha : a ∈ A (p i + p j)) (M : Matrix I J R),
          Homogeneous A p q d M →
            Homogeneous A p q d (rowAdd i j a M)) ∧
      (∀ (hij : i ≠ j) (M : Matrix I J R),
          rowAdd i j (-a) (rowAdd i j a M) = M) ∧
      (∀ (hij : i ≠ j),
          Homogeneous A p p 0
              (1 + Matrix.single i j a) ↔ a ∈ A (p i + p j)) := by
  sorry
end OMA.S_mo_246949
