import Mathlib

namespace OMA.S_mo_510112

/-- The vanishing loci of the first `k` observations of a matrix orbit
stabilize by the dimension. The observation is a linear functional, so this
includes reading the first coordinate in the question. -/
theorem main :
    ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (A : V →ₗ[K] V) (x : V) (observe : V →ₗ[K] K),
      (∀ i < Module.finrank K V, observe ((A ^ i) x) = 0) →
      ∀ i : ℕ, observe ((A ^ i) x) = 0 := by
  sorry

end OMA.S_mo_510112
