import Mathlib

/-!
# The covariance operator of a Hilbert-space embedding

Source: https://mathoverflow.net/questions/242947
Credit: @marcusbuffett

The question concerns the adjoint for the original Hilbert norm on the
ambient space. For an injective bounded linear map, its product with that
adjoint is an orthogonal projection exactly when the embedding is an
isometry for that norm. An injective Hilbert–Schmidt map need not be one.
-/

namespace OMA.S_mo_242947

def OrthogonalProjection {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (P : V →L[ℝ] V) : Prop :=
  P.adjoint = P ∧ P.comp P = P

def HilbertSchmidt {U V : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ι : U →L[ℝ] V) : Prop :=
  ∃ (J : Type) (b : HilbertBasis J ℝ U), Summable (fun j => ‖ι (b j)‖ ^ 2)

theorem main :
    (∀ (U V : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] (ι : U →L[ℝ] V),
      Function.Injective ι → (OrthogonalProjection (ι.comp ι.adjoint) ↔ Isometry ι)) ∧
    (∃ ι : ℝ →L[ℝ] ℝ, Function.Injective ι ∧ HilbertSchmidt ι ∧
      ¬ OrthogonalProjection (ι.comp ι.adjoint)) := by sorry

end OMA.S_mo_242947
