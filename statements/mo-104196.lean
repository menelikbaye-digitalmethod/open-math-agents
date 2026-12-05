import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

namespace OMA.S_mo_104196

abbrev Mat := Matrix (Fin 2) (Fin 2) (ZMod 4)

/-- Commutative among its elements and maximal among all commutative
subalgebras, which already contain the scalar matrices. -/
def MaxCommutative (A : Subalgebra (ZMod 4) Mat) : Prop :=
  (∀ a ∈ A, ∀ b ∈ A, Commute a b) ∧
  ∀ B : Subalgebra (ZMod 4) Mat, A ≤ B →
    (∀ a ∈ B, ∀ b ∈ B, Commute a b) → B = A

/-- Maximal commutative subrings containing the scalars need not have the
same order, even in the two-by-two matrices over the integers modulo four. -/
theorem main :
    ∃ A B : Subalgebra (ZMod 4) Mat,
      MaxCommutative A ∧ MaxCommutative B ∧ Nat.card A = 16 ∧ Nat.card B = 32 := by
  sorry

end OMA.S_mo_104196
