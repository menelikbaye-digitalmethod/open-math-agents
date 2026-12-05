import Mathlib

/-! Source: https://mathoverflow.net/questions/29067 -/

namespace OMA.S_mo_29067

/-- An infinite discrete space cannot be a continuous bijective image of a densely ordered set with its order topology. -/
theorem main :
    ∀ (X : Type) [TopologicalSpace X] [LinearOrder X] [OrderTopology X] [DenselyOrdered X]
      (f : X → ℕ), Continuous f → Function.Surjective f → ¬ Function.Injective f := by sorry

end OMA.S_mo_29067
