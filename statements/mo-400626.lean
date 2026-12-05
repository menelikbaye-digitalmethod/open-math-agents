import Mathlib

/-! # Equivariant line bundles and connections
Source: https://mathoverflow.net/questions/400626

A negative answer already occurs for the trivial action of the cyclic group of
order two on the one-point CW complex. The underlying complex line is `ℂ`,
with its usual Hermitian metric. A lift is a homomorphism into unitary scalars
(modeled here by the norm-one subgroup of `ℂˣ`). The ordinary connection on
this line over a point is unique: its base connection and curvature forms are
zero, all integrals on the base vanish and all ordinary holonomies are trivial.
Thus even the entire underlying bundle with connection, not just specified
integrals on fixed regions, cannot distinguish the following two lifts.
-/
namespace OMA.S_mo_400626

theorem main :
    ∃ ρ σ : Multiplicative (ZMod 2) →* ℂˣ,
      (∀ g, ‖(ρ g : ℂ)‖ = 1 ∧ ‖(σ g : ℂ)‖ = 1) ∧
      ¬ ∃ f : ℂ ≃ₗ[ℂ] ℂ,
        ∀ g z, f ((ρ g : ℂ) * z) = (σ g : ℂ) * f z := by sorry

end OMA.S_mo_400626
