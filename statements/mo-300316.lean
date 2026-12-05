import Mathlib

/-!
# Second symmetric square of the adjoint representation

Source: https://mathoverflow.net/questions/300316
Credit: @zarnab222-dev

The source states the experimental Fact: g is a constituent of S^2 g if and only if g is of type A_n with n at
least 2, and adds that in type A_n the corresponding symmetric product is X o Y = XY + YX - (2/(n+1)) Tr(XY) Id.
This states the if direction in that concrete form: for every n at least 2, on traceless complex matrices of
size n+1 (the Lie algebra sl(n+1) of type A_n) the product X o Y is again traceless, is symmetric, is equivariant
for the adjoint action (the bracket [Z, W] written as ZW - WZ acts as a derivation of o), and is not identically
zero. Such a nonzero equivariant map from S^2 g to the simple module g exhibits g as a constituent of S^2 g.
-/

namespace OMA.S_mo_300316

/-- The symmetric product of the source on matrices of size `n + 1`. -/
noncomputable def sprod {n : ℕ} (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  X * Y + Y * X - ((2 : ℂ) / (n + 1) * Matrix.trace (X * Y)) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)

theorem main : ∀ n : ℕ, 2 ≤ n →
    (∀ X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, Matrix.trace X = 0 → Matrix.trace Y = 0 →
      Matrix.trace (sprod X Y) = 0 ∧ sprod X Y = sprod Y X) ∧
    (∀ X Y Z : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      Z * sprod X Y - sprod X Y * Z = sprod (Z * X - X * Z) Y + sprod X (Z * Y - Y * Z)) ∧
    (∃ X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, Matrix.trace X = 0 ∧ Matrix.trace Y = 0 ∧
      sprod X Y ≠ 0) := by
  sorry

end OMA.S_mo_300316
