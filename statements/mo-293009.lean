import Mathlib

namespace OMA.S_mo_293009

/-- Source: https://mathoverflow.net/questions/293009
The Schur-lemma step explicitly used in the question: a finite-dimensional
simple module over a commutative complex algebra has complex dimension one.
This does not establish simplicity or finite dimensionality of K-fixed
vectors for an arbitrary maximal compact subgroup. -/
theorem main : ∀ (A V : Type) [CommRing A] [Algebra ℂ A]
    [AddCommGroup V] [Module ℂ V] [Module A V] [IsScalarTower ℂ A V]
    [IsSimpleModule A V] [FiniteDimensional ℂ V], Module.finrank ℂ V = 1 := by
  sorry

end OMA.S_mo_293009