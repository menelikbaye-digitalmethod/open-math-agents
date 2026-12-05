import Mathlib

/-!
# Characterization of minimizer of convex functional

Source: https://mathoverflow.net/questions/257995
-/

namespace OMA.S_mo_257995

/-- Continuous linear subgradients of an extended-real functional at a finite point. -/
def IsSubgradient {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Ψ : X → EReal) (x : X) (a : StrongDual ℝ X) : Prop :=
  ∃ r : ℝ, Ψ x = (r : EReal) ∧ ∀ y, ((r + a (y - x) : ℝ) : EReal) ≤ Ψ y

/-- The norm on the dense subspace is encoded by the norm on the domain of
the injective linear map. The two occurrences of the functional to be minimized
are read as referring to the same functional. -/
theorem main :
    ∀ (X V : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup V] [NormedSpace ℝ V]
      (ι : V →ₗ[ℝ] X) (Ψ : X → EReal) (A : V → StrongDual ℝ X) (u : X),
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) →
      Function.Injective ι → DenseRange ι →
      (∀ x, Ψ x ≠ ⊥) →
      Convex ℝ {p : X × ℝ | Ψ p.1 ≤ (p.2 : EReal)} →
      Continuous (Ψ ∘ ι) → Continuous A →
      (∀ v a, IsSubgradient Ψ (ι v) a ↔ a = A v) →
      (⨅ v, Ψ (ι v)) = (⨅ x, Ψ x) →
      (∀ v, 0 ≤ A v (ι v - u)) →
      ∀ x, Ψ u ≤ Ψ x := by
  sorry

end OMA.S_mo_257995
