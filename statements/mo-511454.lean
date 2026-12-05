import Mathlib

/-!
# MathOverflow 511454

Source: https://mathoverflow.net/questions/511454

Let `H` be a finite-dimensional Kac algebra, that is, a finite-dimensional
Hopf algebra over `ℂ` equipped with a star structure making the
comultiplication a star-homomorphism, and let `K` be a unital left
coideal subalgebra of `H`. Must `K` be closed under the star of `H`?

(In finite dimension a compatible star determines a C⋆-structure, so the
C⋆-identity is not imposed as a separate typeclass, which would conflict
with the algebra instance coming from `HopfAlgebra`.)
-/

open Bialgebra Algebra.TensorProduct

namespace OMA.S_mo_511454

/-- A unital subalgebra `K ⊆ H` is a left coideal when `Δ(K) ⊆ H ⊗ K`. -/
def IsLeftCoidealSubalgebra {H : Type} [Semiring H] [HopfAlgebra ℂ H]
    (K : Subalgebra ℂ H) : Prop :=
  ∀ k ∈ K, comulAlgHom ℂ H k ∈ Set.range (map (AlgHom.id ℂ H) K.val)

/-- A finite-dimensional Hopf algebra over `ℂ` whose comultiplication is a
star-homomorphism. -/
def IsKacAlgebra (H : Type) [Semiring H] [HopfAlgebra ℂ H] [StarRing H] [StarModule ℂ H] : Prop :=
  Module.Finite ℂ H ∧
    ∀ a : H, comulAlgHom ℂ H (star a) = star (comulAlgHom ℂ H a)

theorem main :
    ∀ (H : Type) [Ring H] [HopfAlgebra ℂ H] [StarRing H] [StarModule ℂ H],
      IsKacAlgebra H →
        ∀ (K : Subalgebra ℂ H),
          IsLeftCoidealSubalgebra K →
            ∀ k ∈ K, star k ∈ K := by
  sorry

end OMA.S_mo_511454
