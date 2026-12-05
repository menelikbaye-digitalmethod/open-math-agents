import Mathlib

/-!
# A red and a blue normal fan and their common refinement

Source: https://mathoverflow.net/questions/70255

This is the polytopal case proposed by Kalai. Intersecting the two normal fans with the unit
sphere gives maps on S^n. The common refinement should have a vertex w sharing a face F
with a red vertex and a face G with a blue vertex, with spherical dimensions summing to n.
The corresponding cones have dimensions summing to n + 2. A spherical vertex is a ray.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_70255

abbrev Point (d : ℕ) := Fin d → ℝ
abbrev Functional (d : ℕ) := Module.Dual ℝ (Point d)

/-- Functionals maximizing on all of an exposed face of the convex hull of P. -/
def normalCone {d : ℕ} (P F : Finset (Point d)) : Set (Functional d) :=
  {l | ∀ x ∈ F, ∀ y ∈ P, l y ≤ l x}

/-- The face F is encoded by the nonempty subset of P maximizing a linear functional. -/
def normalFan {d : ℕ} (P : Finset (Point d)) : Set (Set (Functional d)) :=
  {C | ∃ F : Finset (Point d), F.Nonempty ∧
    (∃ l : Functional d, ∀ x, x ∈ F ↔ x ∈ P ∧ ∀ y ∈ P, l y ≤ l x) ∧
    C = normalCone P F}

/-- The cones of a common refinement are all pairwise intersections of cones. -/
def commonRefinement {d : ℕ} (R B : Set (Set (Functional d))) : Set (Set (Functional d)) :=
  {C | ∃ D ∈ R, ∃ E ∈ B, C = D ∩ E}

/-- Dimension of a cone is the dimension of its linear span. -/
noncomputable def coneDim {d : ℕ} (C : Set (Functional d)) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ C)

/-- Intersecting spherical faces have the expected dimension in general position.
The singleton zero cone corresponds to an empty spherical intersection. -/
def InGeneralPosition {d : ℕ} (R B : Set (Set (Functional d))) : Prop :=
  ∀ C ∈ R, ∀ D ∈ B, C ∩ D ≠ {0} → coneDim (C ∩ D) + d = coneDim C + coneDim D

theorem main :
    ∀ (n : ℕ) (red blue : Finset (Point (n + 1))),
      affineSpan ℝ (red : Set (Point (n + 1))) = ⊤ →
      affineSpan ℝ (blue : Set (Point (n + 1))) = ⊤ →
      let R := normalFan red
      let B := normalFan blue
      let M := commonRefinement R B
      InGeneralPosition R B →
      ∃ (u v w F G : Set (Functional (n + 1))),
        u ∈ R ∧ coneDim u = 1 ∧ v ∈ B ∧ coneDim v = 1 ∧ w ∈ M ∧ coneDim w = 1 ∧
        F ∈ M ∧ G ∈ M ∧ u ⊆ F ∧ w ⊆ F ∧ v ⊆ G ∧ w ⊆ G ∧
        coneDim F + coneDim G = n + 2 := by
  sorry

end OMA.S_mo_70255
