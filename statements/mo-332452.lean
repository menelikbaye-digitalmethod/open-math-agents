import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Data.Rat.Defs

/-!
# Cospectrality and a common equitable partition do not imply WL1 cospectrality

Source: Sirolf, https://mathoverflow.net/questions/332452, revised question.

Simple graphs are represented by symmetric zero-one adjacency matrices with
zero diagonal. The graphs are on the same vertex set and use the same
partition map, so corresponding parts automatically have equal sizes.
The syntax uses rational coefficients, a subset of the allowed complex
coefficients. Characteristic polynomials and all these operations commute
with scalar extension from the rationals to the complexes.
-/

namespace OMA.S_mo_332452

abbrev Mat := Matrix (Fin 13) (Fin 13) ℚ

def IsAdjacency (A : Mat) : Prop :=
  (∀ i j, A i j = A j i) ∧ (∀ i, A i i = 0) ∧
    (∀ i j, A i j = 0 ∨ A i j = 1)

def CommonEquitable (A B : Mat) : Prop :=
  ∃ (c : Fin 13 → Fin 3) (q : Matrix (Fin 3) (Fin 3) ℚ), Function.Surjective c ∧
    ∀ i k, (∑ j, if c j = k then A i j else 0) = q (c i) k ∧
      (∑ j, if c j = k then B i j else 0) = q (c i) k

inductive Expr where
  | variable
  | identity
  | ones
  | add (x y : Expr)
  | mul (x y : Expr)
  | transpose (x : Expr)
  | scale (a : ℚ) (x : Expr)
  | rowDiag (x : Expr)

def eval (A : Mat) : Expr → Mat
  | .variable => A
  | .identity => 1
  | .ones => Matrix.of (fun _ _ => 1)
  | .add x y => eval A x + eval A y
  | .mul x y => eval A x * eval A y
  | .transpose x => (eval A x).transpose
  | .scale a x => a • eval A x
  | .rowDiag x => Matrix.diagonal fun i => ∑ j, eval A x i j

theorem main :
    ∃ A B : Mat, IsAdjacency A ∧ IsAdjacency B ∧ CommonEquitable A B ∧
      A.charpoly = B.charpoly ∧
      ∃ e : Expr, (eval A e).charpoly ≠ (eval B e).charpoly := by
  sorry

end OMA.S_mo_332452
