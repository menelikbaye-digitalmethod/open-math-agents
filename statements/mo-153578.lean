import Mathlib

/-!
# Which groups are the unitary group of a C*-algebra?

Source: https://mathoverflow.net/questions/153578
Credit: @nixhound

The question asks for the range of the unitary-group construction. We use unital
complex C*-algebras. The norm-topological interpretation appears explicitly in the
source discussion. For an abstract group, one can quantify over compatible group
topologies on both sides. The usual convention allowing the zero algebra includes
the trivial group.

The criterion below uses only finite complex sums on the given group. In the
forward direction the seminorm comes from evaluating such sums in the algebra.
An element close to unitary on both sides is close to its unitary polar factor.
Conversely, complete the group algebra modulo the null space of the seminorm.
Rounding finite sums that approximate a unitary, and then using completeness
on the group elements, shows that every unitary in this completion comes from G.
-/

namespace OMA.S_mo_153578

universe u

variable {G : Type u} [Group G]

/-- The basis element indexed by a group element in the complex group algebra. -/
noncomputable def symbol (g : G) : MonoidAlgebra ℂ G := MonoidAlgebra.single g 1

/-- The group algebra involution conjugates coefficients and inverts group elements. -/
noncomputable def adjoint (a : MonoidAlgebra ℂ G) : MonoidAlgebra ℂ G :=
  a.coeff.sum fun g z => MonoidAlgebra.single g⁻¹ (star z)

/-- Distances between the group elements, computed on finite sums. -/
noncomputable def symbolDist (p : RingSeminorm (MonoidAlgebra ℂ G)) (g h : G) : ℝ :=
  p (symbol g - symbol h)

/-- Every Cauchy sequence of group elements converges to a group element. -/
def completeSymbols (p : RingSeminorm (MonoidAlgebra ℂ G)) : Prop :=
  ∀ s : ℕ → G,
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, symbolDist p (s m) (s n) < ε) →
    ∃ g : G, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, symbolDist p (s n) g < ε

/-- Simultaneously small left and right unitary defects allow rounding to a group symbol. -/
def roundsToSymbols (p : RingSeminorm (MonoidAlgebra ℂ G)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ a : MonoidAlgebra ℂ G,
    p (adjoint a * a - 1) < η → p (a * adjoint a - 1) < η →
    ∃ g : G, p (a - symbol g) < ε

/-- An intrinsic test on the group algebra and the specified topology of G. -/
def admitsUnitarySeminorm [TopologicalSpace G] : Prop :=
  ∃ p : RingSeminorm (MonoidAlgebra ℂ G),
    (∀ (z : ℂ) a, p (z • a) = ‖z‖ * p a) ∧
    (∀ a, p (adjoint a) = p a) ∧
    (∀ a, p (adjoint a * a) = (p a) ^ 2) ∧
    (∀ g h : G, symbolDist p g h = 0 → g = h) ∧
    completeSymbols p ∧ roundsToSymbols p ∧
    ∀ S : Set G, IsOpen S ↔ ∀ g ∈ S, ∃ ε : ℝ, 0 < ε ∧
      ∀ h : G, symbolDist p g h < ε → h ∈ S

theorem main : ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G],
    (∃ (A : Type u) (_ : CStarAlgebra A), Nonempty (G ≃ₜ* unitary A)) ↔
      admitsUnitarySeminorm (G := G) := by
  sorry

end OMA.S_mo_153578
