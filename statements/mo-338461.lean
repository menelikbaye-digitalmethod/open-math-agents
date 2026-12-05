import Mathlib

/-! # About the geometry of the set of weights that is strongly linked to λ
https://mathoverflow.net/questions/338461

Use the Euclidean realization of the roots (or its Hermitian complexification),
with `α` enumerating the positive roots. Convex hulls are real. No root-system
axioms are needed for this geometric property, so the family is left arbitrary.
-/
namespace OMA.S_mo_338461

variable {ι 𝕜 E : Type*} [Fintype ι] [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- Half-sum of the positive roots. -/
noncomputable def rho (α : ι → E) : E := (2 : 𝕜)⁻¹ • ∑ i, α i

/-- Dot reflection through the shifted root hyperplane. -/
noncomputable def dot (α : ι → E) (i : ι) (x : E) : E :=
  ((Submodule.span 𝕜 {α i}).orthogonal).reflection (x + rho (𝕜 := 𝕜) α) - rho (𝕜 := 𝕜) α

/-- One descending step: the difference is a nonzero sum of positive roots. -/
def down (α : ι → E) (x y : E) : Prop :=
  (∃ i, y = dot (𝕜 := 𝕜) α i x) ∧ y ≠ x ∧ x - y ∈ AddSubmonoid.closure (Set.range α)

def X (α : ι → E) (lam : E) : Set E := {y | Relation.ReflTransGen (down (𝕜 := 𝕜) α) lam y}

/-- The linked weights are cospherical about minus ρ and are exactly the
extreme points of their convex hull. -/
theorem main : ∀ [InnerProductSpace ℝ E] (α : ι → E) (lam : E),
  X (𝕜 := 𝕜) α lam ⊆ Metric.sphere (-rho (𝕜 := 𝕜) α) ‖lam + rho (𝕜 := 𝕜) α‖ ∧
  (convexHull ℝ (X (𝕜 := 𝕜) α lam)).extremePoints ℝ = X (𝕜 := 𝕜) α lam := by sorry
end OMA.S_mo_338461
