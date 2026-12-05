import Mathlib

/-!
# MathOverflow 324111

Source: https://mathoverflow.net/questions/324111

Let `H` be a finite-dimensional semisimple Hopf algebra over `ℂ`.
Does there exist a Kac algebra (a C⋆-Hopf algebra whose comultiplication
is a star-homomorphism) isomorphic to `H` as a Hopf algebra?

In finite dimension over `ℂ`, a compatible star determines a C⋆-structure,
so the question is equivalent to the existence of a star on `H` making
comultiplication a star-homomorphism.
-/

open Bialgebra

namespace OMA.S_mo_324111

/-- A star structure on a complex Hopf algebra making the comultiplication
a star-homomorphism. -/
structure KacStructure (H : Type) [Semiring H] [HopfAlgebra ℂ H] where
  starRing : StarRing H
  starModule : StarModule ℂ H
  comul_star :
    letI := starRing
    letI := starModule
    ∀ a : H, comulAlgHom ℂ H (star a) = star (comulAlgHom ℂ H a)

theorem main :
    ∀ (H : Type) [Ring H] [HopfAlgebra ℂ H]
      [Module.Finite ℂ H] [IsSemisimpleRing H],
      Nonempty (KacStructure H) := by
  sorry

end OMA.S_mo_324111
