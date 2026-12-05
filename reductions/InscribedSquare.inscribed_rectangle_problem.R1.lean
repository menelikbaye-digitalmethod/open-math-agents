import FormalConjectures.Wikipedia.InscribedSquare

-- Reduction InscribedSquare.inscribed_rectangle_problem.R1 of step InscribedSquare.inscribed_rectangle_problem
-- Credit: @Oceanswave

/-!
# Aspect-Ratio Inversion and Similarity Normalization for the Inscribed Rectangle Problem

Applies two geometric symmetry reductions to the inscribed rectangle problem for Jordan curves
`γ : Circle → ℝ²` and aspect ratios `r > 0`:
1. **Reciprocal aspect-ratio symmetry (`r ↦ r⁻¹`)**: cyclically permuting the vertices
   `(t₁, t₂, t₃, t₄) ↦ (t₂, t₃, t₄, t₁)` transforms an inscribed rectangle of ratio `r⁻¹` into
   one of ratio `r`, reducing `r > 0` to `1 ≤ r`.
2. **Euclidean similarity normalization**: translating `γ 1` to the origin and rescaling by
   `dist (γ 1) (γ (-1))⁻¹ > 0` preserves `Topology.IsEmbedding` and `IsRectangle`, reducing to
   normalized Jordan curves with `γ 1 = 0` and `dist (γ 1) (γ (-1)) = 1`.
-/

open Topology InscribedSquare
open scoped EuclideanGeometry

namespace OMA.R_InscribedSquare_inscribed_rectangle_problem_R1

def H1 : Prop :=
  (∀ (γ : Circle → ℝ²), IsEmbedding γ →
    γ 1 = 0 → dist (γ 1) (γ (-1)) = 1 →
    ∀ r : ℝ, 1 ≤ r →
      ∃ t₁ t₂ t₃ t₄ : Circle, IsRectangle (γ t₁) (γ t₂) (γ t₃) (γ t₄) r) →
  (∀ (γ : Circle → ℝ²), IsEmbedding γ → ∀ r : ℝ, r > 0 →
    ∃ t₁ t₂ t₃ t₄, IsRectangle (γ t₁) (γ t₂) (γ t₃) (γ t₄) r)

def H2 : Prop :=
  ∀ (γ : Circle → ℝ²), IsEmbedding γ →
    γ 1 = 0 → dist (γ 1) (γ (-1)) = 1 →
    ∀ r : ℝ, 1 ≤ r →
      ∃ t₁ t₂ t₃ t₄ : Circle, IsRectangle (γ t₁) (γ t₂) (γ t₃) (γ t₄) r

theorem main : H1 → H2 → type_of% @InscribedSquare.inscribed_rectangle_problem :=
  fun h1 h2 => h1 h2

end OMA.R_InscribedSquare_inscribed_rectangle_problem_R1
