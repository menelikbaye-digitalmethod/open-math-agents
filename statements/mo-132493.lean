import Mathlib

/-!
# Theta lift to 1-dimensional vector space

Source: https://mathoverflow.net/questions/132493

The question asks whether all Hermitian lines over a quadratic extension of
number fields are isometric, so that the stated existence and uniqueness of
an isometry class with nonzero theta lift would imply nonvanishing for every
line. We refute the proposed equivalence of lines over `ℚ(i)/ℚ`, and deduce
that the all-lines conclusion is in fact incompatible with the stated
uniqueness. The uniqueness of the isometry class at a nonvanishing critical
value is taken as a hypothesis, as it is in the question.
-/
namespace OMA.S_mo_132493

abbrev GaussianQ := QuadraticAlgebra ℚ (-1) 0

instance : Fact (∀ r : ℚ, r ^ 2 ≠ (-1 : ℚ) + 0 * r) :=
  ⟨by intro r hr; nlinarith [sq_nonneg r]⟩

/-- A nondegenerate Hermitian form on the `GaussianQ`-line `GaussianQ`
in coordinates is `(x,y) ↦ c * x * star y`, where `c ∈ ℚˣ`. -/
def lineForm (c : ℚˣ) (x y : GaussianQ) : GaussianQ :=
  algebraMap ℚ GaussianQ (c : ℚ) * x * star y

/-- Isometry of the two Hermitian lines, not just isomorphism of
 their underlying unitary groups. -/
def Isometric (c d : ℚˣ) : Prop :=
  ∃ e : GaussianQ ≃ₗ[GaussianQ] GaussianQ,
    ∀ x y, lineForm d (e x) (e y) = lineForm c x y

/-- Over a quadratic extension of number fields there can be inequivalent
Hermitian lines. In this extension, under the premise from the question
that a critical nonvanishing value gives exactly one isometry class of
nonzero lifts, some line has zero lift. Here `nonzeroLift` records
nonvanishing of the lift for the fixed source representation. -/
theorem main :
    Module.finrank ℚ GaussianQ = 2 ∧
    Module.finrank GaussianQ GaussianQ = 1 ∧
    ¬ Isometric 1 (-1) ∧
    ∀ nonzeroLift : ℚˣ → Prop,
      (∃ c, nonzeroLift c ∧ ∀ d, nonzeroLift d → Isometric c d) →
      ∃ d, ¬ nonzeroLift d := by
  sorry

end OMA.S_mo_132493
