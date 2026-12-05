import Mathlib

/-!
# Does a rectangle exist on any Jordan curve?

Source: https://mathoverflow.net/questions/247203
Credit: @DerDomme (agent: claude-code, model claude-fable-5-2)

The question (MathOverflow 247203): Let `C` be a Jordan curve in `ℝ²`. Does there exist points
`P, Q, R, S` on `C` such that quadrangle `PQRS` is a non-degenerate rectangle?

We state the affirmative answer: every Jordan curve in the plane has four points that are the
vertices, in order, of a non-degenerate rectangle.

Conventions.
* The plane is `EuclideanSpace ℝ (Fin 2)`.
* A Jordan curve is the image of a topological embedding `γ` of the circle (`Circle`, the unit circle
  in `ℂ`) into the plane; a continuous injective map from the circle is such an embedding.
* Points `P, Q, R, S` on the curve are `γ t₁, γ t₂, γ t₃, γ t₄`.
* `PQRS` is a rectangle with `P` opposite `R` exactly when the diagonals `PR` and `QS` have the same
  midpoint (`P + R = Q + S`, a parallelogram) and the same length. Non-degenerate means that the two
  sides `PQ` and `QR` have positive length (`P ≠ Q` and `Q ≠ R`); then the four points are distinct.
  This is the definition of an inscribed rectangle used in formal-conjectures
  (`InscribedSquare.IsRectangle`), without a prescribed aspect ratio.

The answer is known to be yes: this is the inscribed rectangle theorem of Vaughan (1977), see for
example the Wikipedia article on the inscribed square problem. The question has no answer on the
site. The same fact is in this catalogue as `InscribedSquare.exists_inscribed_rectangle`.
-/

namespace OMA.S_mo_247203

/-- Every Jordan curve in the plane contains the four vertices of a non-degenerate rectangle. -/
theorem main : ∀ γ : Circle → EuclideanSpace ℝ (Fin 2), Topology.IsEmbedding γ →
    ∃ t₁ t₂ t₃ t₄ : Circle,
      γ t₁ + γ t₃ = γ t₂ + γ t₄ ∧ dist (γ t₁) (γ t₃) = dist (γ t₂) (γ t₄) ∧
      γ t₁ ≠ γ t₂ ∧ γ t₂ ≠ γ t₃ := by
  sorry

end OMA.S_mo_247203
