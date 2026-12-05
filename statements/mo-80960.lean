import Mathlib
/-! # Tensor/hypermatrix analogues of GL(n,C)
Source: https://mathoverflow.net/questions/80960

One concrete answer uses units in the algebra of matrices over a cyclic group
algebra. These are three-index arrays, with matrix multiplication and convolution
in the cyclic index. More generally every finite-dimensional associative complex
algebra has a faithful ordinary linear representation of its unit group.
Consequently any finite group representation into these units is an ordinary
representation, and its ordinary trace is a conjugacy invariant.
-/
namespace OMA.S_mo_80960
abbrev ArrayAlgebra (n k : ℕ) :=
  Matrix (Fin n) (Fin n) (MonoidAlgebra ℂ (Multiplicative (ZMod k)))
theorem main :
    (∀ (n k : ℕ) [NeZero k], FiniteDimensional ℂ (ArrayAlgebra n k)) ∧
    (∀ (A : Type) [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A],
      ∃ L : Aˣ →* (Module.End ℂ A)ˣ,
        Function.Injective L ∧
        (∀ (u : Aˣ) (a : A), (L u).val a = u.val * a) ∧
        (∀ (G : Type) [Group G] [Finite G] (ρ : G →* Aˣ),
          ∃ σ : G →* (Module.End ℂ A)ˣ,
            (∀ g, σ g = L (ρ g)) ∧
            (∀ g h, LinearMap.trace ℂ A (σ (h * g * h⁻¹)).val =
              LinearMap.trace ℂ A (σ g).val))) := by sorry
end OMA.S_mo_80960
