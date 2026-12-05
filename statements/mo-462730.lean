import Mathlib
/-! # Representation theory of reductive Lie algebras
Source: https://mathoverflow.net/questions/462730

Representations of gl_n are precisely linear actions whose restriction to the
traceless matrices is a representation and whose value on the identity commutes
with that restriction. The reconstruction formula specifies the action on every
matrix. The target can be End(V), with no dimension restriction on V.
-/
namespace OMA.S_mo_462730
open Matrix

theorem main : ∀ {n : ℕ} {K A : Type*} [Field K] [CharZero K]
    [Ring A] [Algebra K A] (hn : (n : K) ≠ 0)
    (f : Matrix (Fin n) (Fin n) K →ₗ[K] A),
    ((∀ X Y, f (X * Y - Y * X) = f X * f Y - f Y * f X) ↔
      (∀ X Y, Matrix.trace X = 0 → Matrix.trace Y = 0 →
        f (X * Y - Y * X) = f X * f Y - f Y * f X) ∧
      (∀ X, Matrix.trace X = 0 → f X * f 1 = f 1 * f X)) ∧
    (∀ X : Matrix (Fin n) (Fin n) K,
      Matrix.trace (X - (Matrix.trace X / (n : K)) • 1) = 0 ∧
      f X = f (X - (Matrix.trace X / (n : K)) • 1) +
        (Matrix.trace X / (n : K)) • f 1) := by sorry
end OMA.S_mo_462730
