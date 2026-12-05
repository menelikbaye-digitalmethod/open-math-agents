import Mathlib.RingTheory.Morita.Basic

/-!
# Morita equivalence of a commutative ring and a coproduct `A ⨿ A`

Source: https://mathoverflow.net/questions/214979

Given a unital commutative ring `K` and a unital associative `K`-algebra `A` different from `K`,
the source asks whether `K` can be Morita equivalent (as a `K`-algebra) to `A ⨿ A`, where
`A ⨿ A` is the coproduct in the category of unital associative `K`-algebras.

Conventions:
* `IsAlgCoproduct K A R ι₁ ι₂` asserts the universal property of the coproduct `A ⨿ A` in the
  category of unital associative `K`-algebras.
* `IsEmpty (A ≃ₐ[K] K)` formalizes that `A` is different from `K` as a `K`-algebra.
* `IsMoritaEquivalent K K R` is Mathlib's `K`-linear Morita equivalence between the `K`-algebras
  `K` and `R`.
-/

namespace OMA.S_mo_214979

/-- `R` together with `ι₁, ι₂ : A →ₐ[K] R` is the coproduct `A ⨿ A` in the category of
unital associative `K`-algebras. -/
def IsAlgCoproduct (K : Type) [CommRing K] (A : Type) [Ring A] [Algebra K A]
    (R : Type) [Ring R] [Algebra K R] (ι₁ ι₂ : A →ₐ[K] R) : Prop :=
  ∀ (B : Type) [Ring B] [Algebra K B] (f₁ f₂ : A →ₐ[K] B),
    ∃! ψ : R →ₐ[K] B, ψ.comp ι₁ = f₁ ∧ ψ.comp ι₂ = f₂

theorem main :
    ∃ (K : Type) (_ : CommRing K)
      (A : Type) (_ : Ring A) (_ : Algebra K A)
      (R : Type) (_ : Ring R) (_ : Algebra K R)
      (ι₁ ι₂ : A →ₐ[K] R),
      IsEmpty (A ≃ₐ[K] K) ∧
      IsAlgCoproduct K A R ι₁ ι₂ ∧
      IsMoritaEquivalent K K R := by
  sorry

end OMA.S_mo_214979
