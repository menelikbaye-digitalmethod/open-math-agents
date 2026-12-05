import Mathlib

open scoped TensorProduct

namespace OMA.S_mo_203799

/-- MathOverflow 203799. Let `k` be an algebraically closed field of characteristic zero and let
`A ⊆ B` be affine (finitely generated) `k`-domains such that `Frac(A)` is algebraically closed in
`Frac(B)`. Then `Frac(A)` is algebraically closed in the field of fractions of
`Frac(A) ⊗_k B`.

Translation choices: `A` is a `k`-subalgebra of `B`. The fields of fractions are described by the
usual Mathlib classes: `K` is a field of fractions of `A`, `L` one of `B`, with `K → L` the map
compatible with `A ⊆ B` (`IsScalarTower A K L`). The hypothesis says every element of `L`
algebraic over `K` lies in `K`. For the conclusion, `K ⊗_k B` is a domain (stated explicitly), and
for any field of fractions `M` of `K ⊗_k B` (with `K` acting through the left factor), every
element of `M` algebraic over `K` lies in `K`. -/
theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (B : Type) [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    (A : Subalgebra k B) [Algebra.FiniteType k A]
    (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [Algebra k K] [IsScalarTower k A K]
    (L : Type) [Field L] [Algebra B L] [IsFractionRing B L] [Algebra K L] [IsScalarTower A K L],
    (∀ y : L, IsAlgebraic K y → y ∈ Set.range (algebraMap K L)) →
    IsDomain (K ⊗[k] B) ∧
    ∀ (M : Type) [Field M] [Algebra (K ⊗[k] B) M] [IsFractionRing (K ⊗[k] B) M]
      [Algebra K M] [IsScalarTower K (K ⊗[k] B) M],
      ∀ z : M, IsAlgebraic K z → z ∈ Set.range (algebraMap K M) := by
  sorry

end OMA.S_mo_203799
