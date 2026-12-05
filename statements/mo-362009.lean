import Mathlib

/-!
# Typical fibres of the commutator map of SO(3)

Source: https://mathoverflow.net/questions/362009

For a compact connected semisimple Lie group `G`, the commutator map is
`π : G × G → G`, `π (y, z) = y z y⁻¹ z⁻¹`. The question asks for the homeomorphism type of the
fibre `π⁻¹(w)` for typical `w`, and suggests that it might be homeomorphic to `G`, noting that even
the case `G = SO(3)` is unclear.

The statement below is that suggestion for `G = SO(3)`: the fibres over a dense set of points `w`
are homeomorphic to `G`. A dense set is the weakest reading of "typical" (residual sets and sets of
full Haar measure are dense), so a disproof rules out every stronger reading as well.
-/

namespace OMA.S_mo_362009

/-- The rotation group `SO(3)`, with the subspace topology from real `3 × 3` matrices. -/
abbrev SO3 := Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The fibre of the commutator map `(y, z) ↦ y z y⁻¹ z⁻¹` over `w`. -/
def fiber (w : SO3) : Set (SO3 × SO3) :=
  {p | p.1 * p.2 * p.1⁻¹ * p.2⁻¹ = w}

/-- The fibres of the commutator map over a dense set of `w ∈ SO(3)` are homeomorphic to `SO(3)`. -/
theorem main : ∃ S : Set SO3, Dense S ∧ ∀ w ∈ S, Nonempty (fiber w ≃ₜ SO3) := by
  sorry

end OMA.S_mo_362009
