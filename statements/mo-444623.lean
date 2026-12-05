import Mathlib

namespace OMA.S_mo_444623
open CategoryTheory
noncomputable local instance : HasDerivedCategory (ModuleCat.{0} ℚ) :=
  HasDerivedCategory.standard _

/-- Orlov's theorem on fully faithful functors between derived categories.
Source: https://mathoverflow.net/questions/444623

The point example: the identity transform of Spec ℚ has diagonal kernel ℚ[0].
We compute its automorphism group in the derived category, and assert that
there are distinct automorphisms. The degree-zero object is bounded with
finite-dimensional cohomology, so it is also an object of Dᵇ(coh Spec ℚ).
-/
theorem main :
    Nonempty (ℚˣ ≃* Aut ((DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj
      (ModuleCat.of ℚ ℚ))) ∧
    ∃ a b : Aut ((DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj
      (ModuleCat.of ℚ ℚ)), a ≠ b := by sorry

end OMA.S_mo_444623
