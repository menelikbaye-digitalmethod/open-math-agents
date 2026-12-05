import Mathlib

/-!
# OEIS A308838: orders of Parker finite fields of odd characteristic

Source: https://oeis.org/A308838
Credit: Sudharsan Rajendiran

A field is called Parker if no 3 X 3 magic square of 9 distinct squared elements can be formed.
A308838 lists the orders of Parker finite fields of odd characteristic:
`3, 5, 7, 9, 11, 13, 17, 19, 23, 25, 27, 31, 43, 47, 67, 243`. The OEIS entry states the conjecture
that the sequence is complete. We state: a finite field `F` of characteristic different from 2 is
Parker if and only if its order is one of these 16 numbers.

Conventions: a 3 X 3 magic square is `M : Fin 3 → Fin 3 → F` whose three rows, three columns and
two diagonals all have the same sum; its entries are 9 distinct squared elements when
`(i, j) ↦ M i j` is injective and every entry is a square (`IsSquare`, i.e. `x * x` for some `x`).
For odd characteristic, `ringChar F ≠ 2`.
-/

namespace OMA.S_oeis_a308838

/-- `M` is a 3 X 3 magic square: all rows, columns and both diagonals have the same sum. -/
def IsMagic {F : Type*} [Field F] (M : Fin 3 → Fin 3 → F) : Prop :=
  let s := M 0 0 + M 0 1 + M 0 2
  (∀ i, M i 0 + M i 1 + M i 2 = s) ∧ (∀ j, M 0 j + M 1 j + M 2 j = s) ∧
    M 0 0 + M 1 1 + M 2 2 = s ∧ M 0 2 + M 1 1 + M 2 0 = s

/-- `F` is Parker: there is no 3 X 3 magic square of 9 distinct squared elements of `F`. -/
def IsParker (F : Type*) [Field F] : Prop :=
  ¬ ∃ M : Fin 3 → Fin 3 → F,
    Function.Injective (fun p : Fin 3 × Fin 3 => M p.1 p.2) ∧ (∀ i j, IsSquare (M i j)) ∧ IsMagic M

/-- The 16 known terms of A308838. -/
def known : Finset ℕ := {3, 5, 7, 9, 11, 13, 17, 19, 23, 25, 27, 31, 43, 47, 67, 243}

theorem main :
    ∀ (F : Type) [Field F] [Fintype F], ringChar F ≠ 2 → (IsParker F ↔ Fintype.card F ∈ known) := by
  sorry

end OMA.S_oeis_a308838
