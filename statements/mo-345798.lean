import Mathlib

/-!
# A Bézout ring with non-trivial Picard group

Source: https://mathoverflow.net/questions/345798
Credit: @petepp2

A commutative ring is Bézout if its finitely generated ideals are principal. Is there a Bézout
ring `R` with `Pic(R) ≠ 0`, i.e. with a rank one projective module that is not free?

The elements of `Pic(R)` are the invertible modules: those `M` with `M ⊗ N ≅ R` for some `N`
(equivalently, finitely generated projective of constant rank one). We state the positive
answer.
-/

namespace OMA.S_mo_345798

/-- MathOverflow 345798: some Bézout ring has an invertible module that is not free. -/
theorem main : ∃ (R : Type) (_ : CommRing R), IsBezout R ∧
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module R M) (N : Type) (_ : AddCommGroup N)
      (_ : Module R N), Nonempty (TensorProduct R M N ≃ₗ[R] R) ∧ ¬ Nonempty (M ≃ₗ[R] R) := by
  sorry

end OMA.S_mo_345798
