import Mathlib
/-! # Kac-Moody Lie algebra as derivations of associative algebras
https://mathoverflow.net/questions/358566

The adjoint Lie homomorphism on the traceless matrices (split type A₁)
is injective and its image is exactly the associative algebra derivations of M₂(ℚ).
-/
namespace OMA.S_mo_358566
abbrev M := Matrix (Fin 2) (Fin 2) ℚ

theorem main :
    (∀ D : Module.End ℚ M, (∀ X Y : M, D (X * Y) = D X * Y + X * D Y) ↔
      ∃! A : {A : M // A.trace = 0}, ∀ X : M, D X = A.val * X - X * A.val) := by sorry
end OMA.S_mo_358566
