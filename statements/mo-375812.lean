import Mathlib

namespace OMA.S_mo_375812

/-- The real plane, represented by the complex numbers, admits a
continuous injective self-map with dense image that is not proper.
In particular a dense embedding of the plane need not be a cell-like
map in the sense of a proper map with cell-like fibers. -/
theorem main :
    ∃ f : ℂ → ℂ, Continuous f ∧ Function.Injective f ∧ DenseRange f ∧
      Set.range f = Complex.slitPlane ∧ ¬ IsProperMap f := by
  sorry

end OMA.S_mo_375812
