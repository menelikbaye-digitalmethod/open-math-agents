import Mathlib

/-! # Meaning of the support property in the definition of Bridgeland stability condition
Source: https://mathoverflow.net/questions/243120
-/

namespace OMA.S_mo_243120

/-- On the finite-dimensional real numerical charge space, take `S` to be the classes
of semistable objects and `Z` the real-linear extension of the central charge.
The support property says that even limiting unit directions of nonzero classes in
`S` avoid the directions on which the central charge vanishes. The norm may be
any fixed norm on the charge space. -/
theorem main : ∀ (V : Type*) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V)
    (_ : FiniteDimensional ℝ V) (Z : V →ₗ[ℝ] ℂ) (S : Set V),
    (∃ D : ℝ, 0 < D ∧ ∀ v ∈ S, ‖v‖ ≤ D * ‖Z v‖) ↔
      Disjoint (closure ((fun v : V => ‖v‖⁻¹ • v) '' (S \ {0})))
        ((Z.ker : Submodule ℝ V) : Set V) := by sorry

end OMA.S_mo_243120
