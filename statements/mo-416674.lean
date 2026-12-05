import Mathlib

/-!
# Non-split indecomposable algebraic torus over a finite field

Source: https://mathoverflow.net/questions/416674
Credit: Dimitri Koshelev

Is there a non-split algebraic torus T over a finite field 𝔽_q such that:
- T is not 𝔽_q-isomorphic to a direct product of algebraic tori of smaller dimensions;
- the group T(𝔽_q) contains a subgroup isomorphic to (ℤ / nℤ)^m for some naturals n, m > 1?
-/

namespace OMA.S_mo_416674

open TensorProduct

/-- A commutative `k`-Hopf algebra `A` represents a `d`-dimensional algebraic torus over `k`
if over `AlgebraicClosure k` it becomes isomorphic as a bialgebra (hence Hopf algebra) to
the group algebra of `ℤ^d`. -/
def IsAlgebraicTorus (k : Type) [Field k] (d : ℕ) (A : Type)
    [CommRing A] [HopfAlgebra k A] : Prop :=
  Nonempty
    ((AlgebraicClosure k) ⊗[k] A ≃ₐc[AlgebraicClosure k]
      AddMonoidAlgebra (AlgebraicClosure k) (Fin d → ℤ))

theorem main :
    ∃ (k : Type) (_ : Field k) (_ : Finite k) (d : ℕ)
      (A : Type) (_ : CommRing A) (_ : HopfAlgebra k A),
      IsAlgebraicTorus k d A ∧
      IsEmpty (A ≃ₐc[k] AddMonoidAlgebra k (Fin d → ℤ)) ∧
      (∀ (d₁ d₂ : ℕ) (A₁ A₂ : Type)
        [CommRing A₁] [HopfAlgebra k A₁]
        [CommRing A₂] [HopfAlgebra k A₂],
        0 < d₁ → 0 < d₂ → d₁ < d → d₂ < d →
        IsAlgebraicTorus k d₁ A₁ → IsAlgebraicTorus k d₂ A₂ →
        IsEmpty (A ≃ₐc[k] A₁ ⊗[k] A₂)) ∧
      (∃ (n m : ℕ), 1 < n ∧ 1 < m ∧
        ∃ φ : (Fin m → Multiplicative (ZMod n)) →* WithConv (A →ₐ[k] k),
          Function.Injective φ) := by
  sorry

end OMA.S_mo_416674
